# PNG Squeeze — lossless PNG compressor

[![Competition](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![Rank](https://make.fun/badge/png-squeeze-01-run-20261127/ahh955/Png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![Reward](https://make.fun/badge/png-squeeze-01-run-20261127/ahh955/Png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

A lossless PNG recompressor that squeezes 8 given PNGs as small as
possible, byte for byte identical pixels (including the colour of
fully transparent pixels). Own PNG decoder, colour-type reduction
(palette / grey / grey+alpha / RGB / RGBA), per-scanline filter choice,
and an own optimal-parsing deflate (hash-chain LZ77, shortest-path DP,
package-merge length-limited Huffman).

Built for the make.fun bounty
[png-squeeze-01-run-20261127](https://make.fun/bounty/png-squeeze-01-run-20261127):
"Write a program that losslessly compresses PNGs".

## How it is made

`main.ts` (Node 22, built-in modules only) reads the 8 inputs from
`/input/i001..i008`, writes `/output/<id>/image.png` for each, and is
fully deterministic: no clock, no environment reads, fixed effort.
Practice-set grade-local score: 708.422/1000 (8/8 answered, L1 regrade
byte-identical), single-run wall ~46.6s of the 60s budget.
