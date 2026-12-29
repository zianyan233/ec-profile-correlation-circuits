# When can two one-sided mediators agree? Circuit tests for correlation in polytope games

[Zenodo DOI](https://doi.org/10.5281/zenodo.25744472)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[EC 2025, author PDF, Appendix B, p. 23](https://cs.nyu.edu/~mohri/pub/pswap.pdf#page=24). A finite necessary and sufficient test for every two-player polytope game, both for a missing profile and for a missing payoff pair. The existence of gaps is known; the square example reuses the source's two tables with different utilities to obtain strict, full-support and robust separation. The classification uses the utilities and is not a polynomial-time claim or a priority claim.

[EC 2025 作者会议稿附录 B 第 23 页](https://cs.nyu.edu/~mohri/pub/pswap.pdf#page=24)。对任意给定的两人多面体博弈，分别判别是否有无法共同实现的相关张量、是否有无法共同实现的收益对。差距存在性已知；方形例沿用原文两张表，改变效用并证明严格、满支撑及扰动稳定的分离。分类依赖效用，不宣称多项式算法或首解。

## Verification

Lean 4.36.0 and Mathlib v4.36.0, one standalone module, ten axiom checks. Proves abstract moment separation, signed gluing and fiber, finite-record classification and the square witness calculations. The game-to-record reduction, sparsity, complexity, perturbations and extension are paper proofs.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Arunachaleswaran, Collina, Mansour, Mohri, Schneider and Sivan, EC 2025, 130–157](https://doi.org/10.1145/3736252.3742511)
- [Author PDF, Appendix B, p. 23, unnumbered question between Theorems 24 and 25](https://cs.nyu.edu/~mohri/pub/pswap.pdf#page=24)
- [Preprint numbering: between Theorems 27 and 28, PDF p. 25](https://arxiv.org/pdf/2502.20229#page=25)
- [Anagnostides et al., COLT 2026, PMLR 336:195–223](https://proceedings.mlr.press/v336/anagnostides26a.html)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
