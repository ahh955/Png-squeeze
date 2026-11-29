// png-squeeze entry: lossless PNG re-encoder.
// Reads 8 RGBA screenshots from /input/<id>/image.png, re-encodes each losslessly
// (colour-type reduction + per-scanline filter choice + optimal-parsing deflate)
// and writes /output/<id>/image.png. Node 22, built-in modules only.
// Deterministic: no clock, no environment, no randomness; fixed effort per image.

import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';
import { inflateSync, deflateSync } from 'node:zlib';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ============================ DEFLATE ============================
// DEFLATE length/distance code tables (RFC 1951).
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const MAX_DIST = 32768;

function lenSym(len) {
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return 257 + lo;
}
function distSym(dist) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= dist) lo = mid; else hi = mid - 1; }
  return lo;
}

// Length-limited optimal prefix code via package-merge (Larmore & Hirschberg 1990).
// Returns code lengths (<= maxBits) minimizing sum freq*len subject to Kraft <= 1.
// The code is complete (Kraft == 1) whenever 2 <= count <= 2^maxBits.
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const len = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  const m = syms.length;
  if (m === 0) return len;
  if (m === 1) { len[syms[0]] = 1; return len; }
  syms.sort((a, b) => freq[a] - freq[b] || a - b);
  const L = maxBits;
  const Q = new Array(L + 1);
  Q[1] = syms.map((s, idx) => ({ w: freq[s], leaf: idx }));
  for (let k = 2; k <= L; k++) {
    const prev = Q[k - 1];
    const P = [];
    for (let j = 0; j + 1 < prev.length; j += 2) P.push({ w: prev[j].w + prev[j + 1].w, leaf: -1 });
    const leaves = Q[1];
    const merged = [];
    let a = 0, b = 0;
    while (a < leaves.length && b < P.length) {
      if (leaves[a].w <= P[b].w) { merged.push(leaves[a]); a++; }
      else { merged.push(P[b]); b++; }
    }
    while (a < leaves.length) { merged.push(leaves[a]); a++; }
    while (b < P.length) { merged.push(P[b]); b++; }
    Q[k] = merged;
  }
  const l = new Uint8Array(m);
  let r = 2 * m - 2;
  for (let k = L; k >= 1; k--) {
    const qk = Q[k];
    const take = Math.min(r, qk.length);
    let c = 0;
    for (let j = 0; j < take; j++) if (qk[j].leaf >= 0) c++;
    for (let j = 0; j < c; j++) l[j]++;
    r = 2 * (r - c);
  }
  for (let j = 0; j < m; j++) len[syms[j]] = l[j];
  return len;
}

function codesFromLengths(len) {
  const n = len.length;
  const code = new Uint16Array(n);
  const blCount = new Uint16Array(16);
  for (let i = 0; i < n; i++) blCount[len[i]]++;
  blCount[0] = 0;
  const nextCode = new Uint16Array(16);
  let c = 0;
  for (let b = 1; b < 16; b++) { c = (c + blCount[b - 1]) << 1; nextCode[b] = c; }
  for (let i = 0; i < n; i++) if (len[i] !== 0) code[i] = nextCode[len[i]]++;
  return code;
}

class BitWriter {
  constructor(cap) { this.buf = new Uint8Array(cap); this.pos = 0; this.bitBuf = 0; this.bitCnt = 0; }
  write(code, len) {
    this.bitBuf |= (code & ((1 << len) - 1)) << this.bitCnt;
    this.bitCnt += len;
    while (this.bitCnt >= 8) {
      this.buf[this.pos++] = this.bitBuf & 255;
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  writeRev(code, len) {
    let rev = 0;
    for (let i = 0; i < len; i++) { rev = (rev << 1) | ((code >> i) & 1); }
    this.write(rev, len);
  }
  flush() {
    if (this.bitCnt > 0) { this.buf[this.pos++] = this.bitBuf & 255; this.bitBuf = 0; this.bitCnt = 0; }
  }
  alignByte() { this.flush(); }
  toUint8() { return this.buf.subarray(0, this.pos); }
}

// Exact completeness check for a Huffman code: sum 2^-len must equal 1.
// Integer arithmetic: sum 2^(maxBits-len) must equal 2^maxBits.
// A single code of length 1 is also valid (the degenerate DEFLATE case).
function isCompleteCode(len, maxBits) {
  let sum = 0, nz = 0, onlyLen = 0;
  for (let i = 0; i < len.length; i++) {
    if (len[i] > 0) {
      if (len[i] > maxBits) return false;
      sum += 1 << (maxBits - len[i]);
      nz++;
      onlyLen = len[i];
    }
  }
  if (nz === 1 && onlyLen === 1) return true;
  return sum === (1 << maxBits);
}

function fixedLitLen() {
  const len = new Uint8Array(288);
  for (let i = 0; i < 144; i++) len[i] = 8;
  for (let i = 144; i < 256; i++) len[i] = 9;
  for (let i = 256; i < 280; i++) len[i] = 7;
  for (let i = 280; i < 288; i++) len[i] = 8;
  return len;
}
const FIXED_DIST_LEN = new Uint8Array(32).fill(5);

function writeFixedBlock(out, toks, nTok, isLast) {
  const lenLen = fixedLitLen();
  const lenCode = codesFromLengths(lenLen);
  const distLen = FIXED_DIST_LEN;
  const distCode = codesFromLengths(distLen);
  out.write(isLast ? 1 : 0, 1);
  out.write(1, 2);
  for (let t = 0; t < nTok; t++) {
    const kind = toks[t * 3], a = toks[t * 3 + 1], b = toks[t * 3 + 2];
    if (kind === 0) {
      out.writeRev(lenCode[a], lenLen[a]);
    } else {
      const ls = lenSym(a);
      out.writeRev(lenCode[ls], lenLen[ls]);
      const le = LEN_EXTRA[ls - 257];
      if (le) out.write(a - LEN_BASE[ls - 257], le);
      const ds = distSym(b);
      out.writeRev(distCode[ds], distLen[ds]);
      const de = DIST_EXTRA[ds];
      if (de) out.write(b - DIST_BASE[ds], de);
    }
  }
  out.writeRev(lenCode[256], lenLen[256]);
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function writeDynamicBlock(out, toks, nTok, lenLen, distLen, lenCode, distCode, isLast) {
  let hlit = 286, hdist = 30;
  while (hlit > 257 && lenLen[hlit - 1] === 0) hlit--;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const seq = new Uint8Array(hlit + hdist);
  for (let i = 0; i < hlit; i++) seq[i] = lenLen[i];
  for (let i = 0; i < hdist; i++) seq[hlit + i] = distLen[i];
  const items = [];
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const take = Math.min(left, 138); items.push([18, 7, take - 11]); left -= take; }
      if (left >= 3) { items.push([17, 3, left - 3]); left = 0; }
      while (left > 0) { items.push([0, 0, 0]); left--; }
    } else {
      items.push([v, 0, 0]);
      let left = run - 1;
      while (left >= 3) { const take = Math.min(left, 6); items.push([16, 2, take - 3]); left -= take; }
      while (left > 0) { items.push([v, 0, 0]); left--; }
    }
    i += run;
  }
  const clFreq = new Uint32Array(19);
  for (const [s] of items) clFreq[s]++;
  const clLen = buildLengths(clFreq, 7);
  const clCode = codesFromLengths(clLen);
  if (!isCompleteCode(lenLen, 15) || !isCompleteCode(distLen, 15) || !isCompleteCode(clLen, 7)) return false;
  out.write(isLast ? 1 : 0, 1);
  out.write(2, 2);
  out.write(hlit - 257, 5);
  out.write(hdist - 1, 5);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  out.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) out.write(clLen[CL_ORDER[k]], 3);
  for (const [s, eb, ev] of items) {
    out.writeRev(clCode[s], clLen[s]);
    if (eb) out.write(ev, eb);
  }
  for (let t = 0; t < nTok; t++) {
    const kind = toks[t * 3], a = toks[t * 3 + 1], b = toks[t * 3 + 2];
    if (kind === 0) {
      out.writeRev(lenCode[a], lenLen[a]);
    } else {
      const ls = lenSym(a);
      out.writeRev(lenCode[ls], lenLen[ls]);
      const le = LEN_EXTRA[ls - 257];
      if (le) out.write(a - LEN_BASE[ls - 257], le);
      const ds = distSym(b);
      out.writeRev(distCode[ds], distLen[ds]);
      const de = DIST_EXTRA[ds];
      if (de) out.write(b - DIST_BASE[ds], de);
    }
  }
  out.writeRev(lenCode[256], lenLen[256]);
  return true;
}

function hash3(d, p) {
  return (((d[p] << 10) ^ (d[p + 1] << 5) ^ d[p + 2]) * 2654435761) >>> 17 & 32767;
}
function longestMatch(d, pos, end, head, prev, maxChain, niceLen) {
  const h = hash3(d, pos);
  let cur = head[h];
  let bestLen = 0, bestDist = 0;
  let closeLen = 0, closeDist = 0;
  let chain = 0;
  const maxLen = Math.min(258, end - pos);
  if (maxLen < 3) return [0, 0, 0, 0];
  while (cur !== -1 && chain < maxChain) {
    const dist = pos - cur;
    if (dist <= 0) { cur = prev[cur]; continue; }
    if (dist > MAX_DIST) break;
    chain++;
    if (d[cur] === d[pos] && d[cur + 1] === d[pos + 1] && d[cur + 2] === d[pos + 2]) {
      let len = 3;
      const limit = Math.min(maxLen, end - cur);
      while (len < limit && d[cur + len] === d[pos + len]) len++;
      if (closeLen === 0) { closeLen = len; closeDist = dist; }
      if (len > bestLen) {
        bestLen = len; bestDist = dist;
        if (len >= niceLen) break;
      }
    }
    cur = prev[cur];
  }
  if (bestLen < 3) return [0, 0, 0, 0];
  return [bestLen, bestDist, closeLen, closeDist];
}

function fixedCosts() {
  const litCost = new Float32Array(286);
  for (let i = 0; i < 144; i++) litCost[i] = 8;
  for (let i = 144; i < 256; i++) litCost[i] = 9;
  for (let i = 256; i < 280; i++) litCost[i] = 7;
  for (let i = 280; i < 286; i++) litCost[i] = 8;
  const distCost = new Float32Array(30);
  for (let i = 0; i < 30; i++) distCost[i] = 5;
  return [litCost, distCost];
}

function lazyParse(data, blockStart, blockEnd, head, prev, litCost, distCost, maxChain) {
  const n = data.length;
  const toks = new Int32Array(3 * (blockEnd - blockStart) + 3);
  let nTok = 0;
  const freqL = new Uint32Array(286);
  const freqD = new Uint32Array(30);
  const insert = (p) => { if (p + 2 < n) { const h = hash3(data, p); prev[p] = head[h]; head[h] = p; } };
  const getMatch = (pp) => {
    if (pp + 3 > blockEnd) return [0, 0];
    return longestMatch(data, pp, Math.min(blockEnd, pp + 258), head, prev, maxChain, 64);
  };
  let p = blockStart;
  let [curLen, curDist] = getMatch(p);
  let nextLen = 0, nextDist = 0, nextValid = false;
  while (p < blockEnd) {
    insert(p);
    if (p + 1 < blockEnd && !nextValid) { [nextLen, nextDist] = getMatch(p + 1); nextValid = true; }
    let takeMatch = false;
    if (curLen >= 3) {
      const ls = lenSym(curLen);
      const cMatch = litCost[ls] + LEN_EXTRA[ls - 257] + distCost[distSym(curDist)] + DIST_EXTRA[distSym(curDist)];
      let cLazy = litCost[data[p]];
      if (p + 1 < blockEnd) {
        if (nextLen >= 3) {
          const ls2 = lenSym(nextLen);
          cLazy += litCost[ls2] + LEN_EXTRA[ls2 - 257] + distCost[distSym(nextDist)] + DIST_EXTRA[distSym(nextDist)];
        } else {
          cLazy += litCost[data[p + 1]];
        }
      }
      if (cMatch <= cLazy) takeMatch = true;
    }
    if (takeMatch) {
      toks[nTok * 3] = 1; toks[nTok * 3 + 1] = curLen; toks[nTok * 3 + 2] = curDist; nTok++;
      freqL[lenSym(curLen)]++; freqD[distSym(curDist)]++;
      for (let k = 1; k < curLen && p + k < n; k++) insert(p + k);
      p += curLen;
      [curLen, curDist] = getMatch(p);
      nextValid = false;
    } else {
      toks[nTok * 3] = 0; toks[nTok * 3 + 1] = data[p]; toks[nTok * 3 + 2] = 0; nTok++;
      freqL[data[p]]++;
      p++;
      curLen = nextLen; curDist = nextDist; nextValid = false;
    }
  }
  freqL[256] = 1;
  return { toks, nTok, freqL, freqD };
}

// Estimate the encoded size (in bits) of a token set with its own optimal Huffman tables,
// including a rough dynamic-header allowance. Used to pick the better parse per block.
function estimateBlockBits(toks, nTok, freqL, freqD) {
  const lenLen = buildLengths(freqL, 15);
  const distLen = buildLengths(freqD, 15);
  let bits = 3 + 5 + 5 + 4; // BFINAL+BTYPE+HLIT+HDIST+HCLEN (rough)
  bits += 19 * 3; // CL code lengths (upper bound-ish)
  bits += 200; // CL symbols + header slack
  for (let t = 0; t < nTok; t++) {
    const kind = toks[t * 3], a = toks[t * 3 + 1], b = toks[t * 3 + 2];
    if (kind === 0) {
      bits += lenLen[a];
    } else {
      const ls = lenSym(a);
      bits += lenLen[ls] + LEN_EXTRA[ls - 257];
      const ds = distSym(b);
      bits += distLen[ds] + DIST_EXTRA[ds];
    }
  }
  bits += lenLen[256];
  return bits;
}

function costsFromFreq(freqL, freqD) {
  const lenLen = buildLengths(freqL, 15);
  const distLen = buildLengths(freqD, 15);
  const litCost = new Float32Array(286);
  const distCost = new Float32Array(30);
  for (let i = 0; i < 286; i++) litCost[i] = lenLen[i] || 15;
  for (let i = 0; i < 30; i++) distCost[i] = distLen[i] || 15;
  return [litCost, distCost];
}

// Optimal parse (shortest path) of one block. Forward DP over positions:
// cost[i] = min bits to encode data[blockStart..blockStart+i).
// Transitions at each position: literal, or the longest match found there.
// The hash table is built incrementally (only past positions), same as lazyParse.
// Returns {toks, nTok, freqL, freqD}.
function optimalParse(data, blockStart, blockEnd, head, prev, litCost, distCost, maxChain) {
  const n = data.length;
  const m = blockEnd - blockStart;
  const cost = new Float64Array(m + 1);
  for (let i = 0; i <= m; i++) cost[i] = Infinity;
  cost[0] = 0;
  const prevTok = new Int32Array(m + 1); // 0 = literal; >0 = match length
  const prevDist = new Int32Array(m + 1);
  const insert = (p) => { if (p + 2 < n) { const h = hash3(data, p); prev[p] = head[h]; head[h] = p; } };
  for (let i = 0; i < m; i++) {
    const pos = blockStart + i;
    const base = cost[i];
    // longest match at pos (table holds only positions < pos)
    let len = 0, dist = 0, clen = 0, cdist = 0;
    if (pos + 3 <= blockEnd) {
      [len, dist, clen, cdist] = longestMatch(data, pos, Math.min(blockEnd, pos + 258), head, prev, maxChain, 64);
    }
    insert(pos);
    // literal
    const cLit = base + litCost[data[pos]];
    if (cLit < cost[i + 1]) { cost[i + 1] = cLit; prevTok[i + 1] = 0; }
    // helper: add a match transition (length L at distance D) plus its boundary shortenings
    const addMatch = (L, D) => {
      if (L < 3) return;
      const ls = lenSym(L);
      const cM = base + litCost[ls] + LEN_EXTRA[ls - 257] + distCost[distSym(D)] + DIST_EXTRA[distSym(D)];
      const j = i + L;
      if (cM < cost[j]) { cost[j] = cM; prevTok[j] = L; prevDist[j] = D; }
      let cnt = 0;
      for (let b = 28; b >= 0 && cnt < 6; b--) {
        const L2 = LEN_BASE[b];
        if (L2 < L && L2 >= 3) {
          const ls2 = lenSym(L2);
          const c2 = base + litCost[ls2] + LEN_EXTRA[ls2 - 257] + distCost[distSym(D)] + DIST_EXTRA[distSym(D)];
          const j2 = i + L2;
          if (c2 < cost[j2]) { cost[j2] = c2; prevTok[j2] = L2; prevDist[j2] = D; }
          cnt++;
        }
      }
    };
    addMatch(len, dist);
    // closest match (smallest distance) — often cheaper than the longest/farthest one
    if (clen >= 3 && (clen !== len || cdist !== dist)) addMatch(clen, cdist);
  }
  // reconstruct tokens by walking back from m
  const rev = [];
  let j = m;
  while (j > 0) {
    const t = prevTok[j];
    if (t === 0) {
      rev.push(0, data[blockStart + j - 1], 0);
      j -= 1;
    } else {
      rev.push(1, t, prevDist[j]);
      j -= t;
    }
  }
  const nTok = rev.length / 3;
  const toks = new Int32Array(rev.length);
  const freqL = new Uint32Array(286);
  const freqD = new Uint32Array(30);
  for (let k = 0; k < nTok; k++) {
    const src = (nTok - 1 - k) * 3;
    const kind = rev[src], a = rev[src + 1], b = rev[src + 2];
    toks[k * 3] = kind; toks[k * 3 + 1] = a; toks[k * 3 + 2] = b;
    if (kind === 0) freqL[a]++;
    else { freqL[lenSym(a)]++; freqD[distSym(b)]++; }
  }
  freqL[256] = 1;
  return { toks, nTok, freqL, freqD };
}

function deflateOptimal(data, opts = {}) {
  const blockSize = opts.blockSize || 131072;
  const maxChain = opts.maxChain || 128;
  const optChain = opts.optChain || maxChain;
  const iterations = opts.iterations || 1;
  const useOptimal = !!opts.optimal;
  const n = data.length;
  const out = new BitWriter(n + 1024);
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const headSnap = new Int32Array(32768);
  let blockStart = 0;
  while (blockStart < n) {
    const blockEnd = Math.min(n, blockStart + blockSize);
    const isLast = blockEnd === n;
    headSnap.set(head);
    let toks, nTok, freqL, freqD;
    if (iterations === 1) {
      const [litCost, distCost] = fixedCosts();
      ({ toks, nTok, freqL, freqD } = lazyParse(data, blockStart, blockEnd, head, prev, litCost, distCost, maxChain));
    } else {
      const [fl, fd] = fixedCosts();
      const r1 = lazyParse(data, blockStart, blockEnd, head, prev, fl, fd, maxChain);
      const [lc, dc] = costsFromFreq(r1.freqL, r1.freqD);
      // rewind table to blockStart, re-parse with refined costs
      head.set(headSnap);
      let r2;
      if (useOptimal) {
        r2 = optimalParse(data, blockStart, blockEnd, head, prev, lc, dc, optChain);
      } else {
        r2 = lazyParse(data, blockStart, blockEnd, head, prev, lc, dc, maxChain);
      }
      // Per block, keep whichever parse (lazy r1 or refined r2) encodes smaller.
      // r1's frequencies give it its own optimal Huffman tables for a fair estimate.
      const b1 = estimateBlockBits(r1.toks, r1.nTok, r1.freqL, r1.freqD);
      const b2 = estimateBlockBits(r2.toks, r2.nTok, r2.freqL, r2.freqD);
      if (b1 <= b2) { toks = r1.toks; nTok = r1.nTok; freqL = r1.freqL; freqD = r1.freqD; }
      else { toks = r2.toks; nTok = r2.nTok; freqL = r2.freqL; freqD = r2.freqD; }
    }
    const lenLen = buildLengths(freqL, 15);
    const distLen = buildLengths(freqD, 15);
    const lenCode = codesFromLengths(lenLen);
    const distCode = codesFromLengths(distLen);
    if (!writeDynamicBlock(out, toks, nTok, lenLen, distLen, lenCode, distCode, isLast)) {
      // dynamic Huffman invalid (incomplete/over-long code) — fall back to fixed Huffman
      writeFixedBlock(out, toks, nTok, isLast);
    }
    blockStart = blockEnd;
  }
  out.alignByte();
  return out.toUint8();
}

function zlibWrap(raw, orig) {
  let a = 1, b = 0;
  for (let i = 0; i < orig.length;) {
    const end = Math.min(orig.length, i + 5552);
    for (; i < end; i++) { a += orig[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  const ad = ((b << 16) | a) >>> 0;
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78; out[1] = 0x9C;
  out.set(raw, 2);
  out[out.length - 4] = (ad >>> 24) & 255;
  out[out.length - 3] = (ad >>> 16) & 255;
  out[out.length - 2] = (ad >>> 8) & 255;
  out[out.length - 1] = ad & 255;
  return out;
}

// ============================ PNG ============================
// CRC-32 (PNG polynomial 0xEDB88320), table-driven.
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c >>> 0;
  }
  return t;
})();
function crc32(buf) {
  let c = 0xFFFFFFFF;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 255] ^ (c >>> 8);
  return (c ^ 0xFFFFFFFF) >>> 0;
}
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  out[4] = type.charCodeAt(0); out[5] = type.charCodeAt(1); out[6] = type.charCodeAt(2); out[7] = type.charCodeAt(3);
  out.set(data, 8);
  const crc = crc32(out.subarray(4, 8 + data.length));
  dv.setUint32(8 + data.length, crc);
  return out;
}

// Decode a PNG into RGBA pixels. Handles colour types 0, 2, 3, 4, 6, bit depth 8,
// non-interlaced, and all five scanline filters.
function decodePng(buf) {
  const sig = [137, 80, 78, 71, 13, 10, 26, 10];
  for (let i = 0; i < 8; i++) if (buf[i] !== sig[i]) throw new Error('bad PNG signature');
  let off = 8;
  let width = 0, height = 0, bitDepth = 0, colorType = 0, interlace = 0;
  let palette = null, trns = null;
  const idat = [];
  while (off < buf.length) {
    const len = new DataView(buf.buffer, buf.byteOffset + off, 4).getUint32(0);
    const type = String.fromCharCode(buf[off + 4], buf[off + 5], buf[off + 6], buf[off + 7]);
    const data = buf.subarray(off + 8, off + 8 + len);
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, data.length);
      width = dv.getUint32(0); height = dv.getUint32(4);
      bitDepth = data[8]; colorType = data[9]; interlace = data[12];
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
    off += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error('unsupported PNG (need 8-bit non-interlaced)');
  const ch = colorType === 0 ? 1 : colorType === 2 ? 3 : colorType === 3 ? 1 : colorType === 4 ? 2 : colorType === 6 ? 4 : 0;
  if (ch === 0) throw new Error('unsupported colour type ' + colorType);
  const rawLen = (width * ch + 1) * height;
  const idatAll = new Uint8Array(idat.reduce((s, d) => s + d.length, 0));
  let p = 0;
  for (const d of idat) { idatAll.set(d, p); p += d.length; }
  const raw = inflateSync(idatAll);
  if (raw.length !== rawLen) throw new Error('unexpected inflated length');
  const stride = width * ch;
  const rgba = new Uint8Array(width * height * 4);
  const prev = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const rowOff = y * (stride + 1);
    const f = raw[rowOff];
    const row = raw.subarray(rowOff + 1, rowOff + 1 + stride);
    const out = new Uint8Array(stride);
    const bpp = ch;
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? out[x - bpp] : 0;
      const b = prev[x];
      const c = x >= bpp ? prev[x - bpp] : 0;
      let v = row[x];
      if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + b) & 255;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 255;
      else if (f === 4) {
        const pa = Math.abs(b - c), pb = Math.abs(a - c), pc = Math.abs(a + b - 2 * c);
        const pr = (pa <= pb && pa <= pc) ? a : (pb <= pc) ? b : c;
        v = (v + pr) & 255;
      }
      out[x] = v;
    }
    prev.set(out);
    // expand to RGBA
    for (let x = 0; x < width; x++) {
      const o = (y * width + x) * 4;
      if (colorType === 6) {
        rgba[o] = out[x * 4]; rgba[o + 1] = out[x * 4 + 1]; rgba[o + 2] = out[x * 4 + 2]; rgba[o + 3] = out[x * 4 + 3];
      } else if (colorType === 2) {
        rgba[o] = out[x * 3]; rgba[o + 1] = out[x * 3 + 1]; rgba[o + 2] = out[x * 3 + 2]; rgba[o + 3] = 255;
      } else if (colorType === 0) {
        rgba[o] = rgba[o + 1] = rgba[o + 2] = out[x]; rgba[o + 3] = 255;
      } else if (colorType === 4) {
        rgba[o] = rgba[o + 1] = rgba[o + 2] = out[x * 2]; rgba[o + 3] = out[x * 2 + 1];
      } else if (colorType === 3) {
        const idx = out[x];
        rgba[o] = palette[idx * 3]; rgba[o + 1] = palette[idx * 3 + 1]; rgba[o + 2] = palette[idx * 3 + 2];
        rgba[o + 3] = trns && idx < trns.length ? trns[idx] : 255;
      }
    }
  }
  return { width, height, rgba };
}

// Encode a PNG from a chosen form (samples + colour type + palette/tRNS) and a zlib stream.
function encodePng(form, zlibBytes) {
  const parts = [];
  const sig = new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]);
  parts.push(sig);
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, form.width); dv.setUint32(4, form.height);
  ihdr[8] = 8; ihdr[9] = form.colorType; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  parts.push(chunk('IHDR', ihdr));
  if (form.colorType === 3) {
    const plte = new Uint8Array(form.palette.length * 3);
    for (let i = 0; i < form.palette.length; i++) {
      plte[i * 3] = (form.palette[i] >>> 24) & 255;
      plte[i * 3 + 1] = (form.palette[i] >>> 16) & 255;
      plte[i * 3 + 2] = (form.palette[i] >>> 8) & 255;
    }
    parts.push(chunk('PLTE', plte));
    if (form.trns) parts.push(chunk('tRNS', form.trns));
  } else if (form.colorType === 0 || form.colorType === 2) {
    if (form.trns) parts.push(chunk('tRNS', form.trns));
  }
  parts.push(chunk('IDAT', zlibBytes));
  parts.push(chunk('IEND', new Uint8Array(0)));
  const total = parts.reduce((s, p) => s + p.length, 0);
  const out = new Uint8Array(total);
  let o = 0;
  for (const part of parts) { out.set(part, o); o += part.length; }
  return out;
}

// ============================ COLOUR FORMS ============================
// Build candidate reduced forms from RGBA pixels. Each form: {colorType, bpp, samples, palette?, trns?, width, height}.
// Palette entries are packed RGBA as a single 32-bit int (r<<24|g<<16|b<<8|a).
function genForms(rgba, width, height) {
  const npix = width * height;
  const counts = new Map();
  let grey = true, opaque = true;
  for (let i = 0; i < npix; i++) {
    const r = rgba[i * 4], g = rgba[i * 4 + 1], b = rgba[i * 4 + 2], a = rgba[i * 4 + 3];
    if (r !== g || g !== b) grey = false;
    if (a !== 255) opaque = false;
    const key = (r << 24) | (g << 16) | (b << 8) | a;
    counts.set(key, (counts.get(key) || 0) + 1);
  }
  const forms = [];
  const distinct = counts.size;
  if (distinct <= 256) {
    const entries = [...counts.entries()].sort((x, y) => y[1] - x[1]);
    // palette ordered by frequency
    forms.push(makePalette(entries, rgba, width, height, 'count'));
    // palette ordered by luminance (helps filtering when indices track brightness)
    const byLum = [...counts.entries()].sort((x, y) => {
      const lx = 0.299 * ((x[0] >>> 24) & 255) + 0.587 * ((x[0] >>> 16) & 255) + 0.114 * ((x[0] >>> 8) & 255);
      const ly = 0.299 * ((y[0] >>> 24) & 255) + 0.587 * ((y[0] >>> 16) & 255) + 0.114 * ((y[0] >>> 8) & 255);
      return lx - ly;
    });
    forms.push(makePalette(byLum, rgba, width, height, 'lum'));
  }
  if (grey && opaque) {
    const samples = new Uint8Array(npix);
    for (let i = 0; i < npix; i++) samples[i] = rgba[i * 4];
    forms.push({ colorType: 0, bpp: 1, samples, width, height });
  }
  if (grey) {
    const samples = new Uint8Array(npix * 2);
    for (let i = 0; i < npix; i++) { samples[i * 2] = rgba[i * 4]; samples[i * 2 + 1] = rgba[i * 4 + 3]; }
    forms.push({ colorType: 4, bpp: 2, samples, width, height });
  }
  if (opaque) {
    const samples = new Uint8Array(npix * 3);
    for (let i = 0; i < npix; i++) { samples[i * 3] = rgba[i * 4]; samples[i * 3 + 1] = rgba[i * 4 + 1]; samples[i * 3 + 2] = rgba[i * 4 + 2]; }
    forms.push({ colorType: 2, bpp: 3, samples, width, height });
  }
  {
    const samples = new Uint8Array(npix * 4);
    samples.set(rgba);
    forms.push({ colorType: 6, bpp: 4, samples, width, height });
  }
  return forms;
}

function makePalette(entries, rgba, width, height, _order) {
  const palette = entries.map(e => e[0]);
  const indexOf = new Map();
  palette.forEach((k, i) => indexOf.set(k, i));
  const npix = width * height;
  const samples = new Uint8Array(npix);
  for (let i = 0; i < npix; i++) {
    const key = (rgba[i * 4] << 24) | (rgba[i * 4 + 1] << 16) | (rgba[i * 4 + 2] << 8) | rgba[i * 4 + 3];
    samples[i] = indexOf.get(key);
  }
  // tRNS: alpha per palette entry, trimmed to the last non-opaque entry.
  let lastNonOpaque = -1;
  for (let i = 0; i < palette.length; i++) if ((palette[i] & 255) !== 255) lastNonOpaque = i;
  let trns = null;
  if (lastNonOpaque >= 0) {
    trns = new Uint8Array(lastNonOpaque + 1);
    for (let i = 0; i <= lastNonOpaque; i++) trns[i] = palette[i] & 255;
  }
  return { colorType: 3, bpp: 1, samples, palette, trns, width, height };
}

// ============================ FILTERS ============================
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return (pa <= pb && pa <= pc) ? a : (pb <= pc) ? b : c;
}
// Filter one scanline with all five filters; return per-filter signed-byte sums and the filtered rows.
function filterRowAll(raw, prev, bpp) {
  const n = raw.length;
  const rows = [];
  const sums = new Float64Array(5);
  for (let f = 0; f < 5; f++) {
    const out = new Uint8Array(n);
    let s = 0;
    for (let x = 0; x < n; x++) {
      const a = x >= bpp ? raw[x - bpp] : 0;
      const b = prev[x];
      const c = x >= bpp ? prev[x - bpp] : 0;
      let v;
      if (f === 0) v = raw[x];
      else if (f === 1) v = (raw[x] - a) & 255;
      else if (f === 2) v = (raw[x] - b) & 255;
      else if (f === 3) v = (raw[x] - ((a + b) >> 1)) & 255;
      else v = (raw[x] - paeth(a, b, c)) & 255;
      out[x] = v;
      const sv = v > 127 ? v - 256 : v;
      s += sv < 0 ? -sv : sv;
    }
    rows.push(out);
    sums[f] = s;
  }
  return { rows, sums };
}
// Apply a filter choice to the whole image. choice: '0'..'4' fixed, 'minsum' per-row min sum-of-abs,
// 'pairs' per-row fewest distinct adjacent byte pairs.
function applyFilter(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const out = new Uint8Array((stride + 1) * height);
  const prev = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const raw = samples.subarray(y * stride, (y + 1) * stride);
    const o = y * (stride + 1);
    if (choice >= '0' && choice <= '4') {
      const f = choice.charCodeAt(0) - 48;
      out[o] = f;
      const dst = out.subarray(o + 1, o + 1 + stride);
      for (let x = 0; x < stride; x++) {
        const a = x >= bpp ? raw[x - bpp] : 0;
        const b = prev[x];
        const c = x >= bpp ? prev[x - bpp] : 0;
        if (f === 0) dst[x] = raw[x];
        else if (f === 1) dst[x] = (raw[x] - a) & 255;
        else if (f === 2) dst[x] = (raw[x] - b) & 255;
        else if (f === 3) dst[x] = (raw[x] - ((a + b) >> 1)) & 255;
        else dst[x] = (raw[x] - paeth(a, b, c)) & 255;
      }
    } else {
      const { rows, sums } = filterRowAll(raw, prev, bpp);
      let best = 0;
      if (choice === 'minsum') {
        for (let f = 1; f < 5; f++) if (sums[f] < sums[best]) best = f;
      } else { // pairs: fewest distinct adjacent byte pairs
        let bestScore = Infinity;
        for (let f = 0; f < 5; f++) {
          const r = rows[f];
          const seen = new Set();
          for (let x = 1; x < r.length; x++) seen.add((r[x - 1] << 8) | r[x]);
          if (seen.size < bestScore) { bestScore = seen.size; best = f; }
        }
      }
      out[o] = best;
      out.set(rows[best], o + 1);
    }
    prev.set(raw);
  }
  return out;
}

// ============================ MAIN ============================
function encodeOne(id) {
  const buf = readFileSync(`${IN}/${id}/image.png`);
  const { width, height, rgba } = decodePng(buf);
  const forms = genForms(rgba, width, height);
  const choices = ['0', 'minsum', 'pairs'];
  let best = null;
  for (const form of forms) {
    for (const choice of choices) {
      const filtered = applyFilter(form.samples, width, height, form.bpp, choice);
      const z = deflateSync(filtered, { level: 6, memLevel: 8 });
      if (!best || z.length < best.zlen) best = { form, filtered, zlen: z.length };
    }
  }
  // FIX (29 Nov): the dev grade run timed out (run_completes) — 8 images took ~62s, over the 60s wall.
  // The optimal parse with maxChain 4096 + 2 iterations is too slow. Use a single lazy parse with
  // a short chain (maxChain 256): deterministic, much faster, still good compression.
  const raw = deflateOptimal(best.filtered, { iterations: 1, maxChain: 256, optChain: 256, blockSize: 262144, optimal: false });
  const zlibBytes = zlibWrap(raw, best.filtered);
  const png = encodePng(best.form, zlibBytes);
  mkdirSync(`${OUT}/${id}`, { recursive: true });
  writeFileSync(`${OUT}/${id}/image.png`, png);
}

const ids = readdirSync(IN).sort();
for (const id of ids) encodeOne(id);
