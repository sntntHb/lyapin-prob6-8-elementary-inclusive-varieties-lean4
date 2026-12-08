# Complete Resolution of Mashevitzky's Problem 6.8 (`FORM-21599`)

[![Verify Lean 4](https://github.com/sntntHb/lyapin-prob6-8-elementary-inclusive-varieties-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/lyapin-prob6-8-elementary-inclusive-varieties-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24832107.svg)](https://doi.org/10.5281/zenodo.24832107)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4287](https://img.shields.io/badge/unsolved--science-PR%20%234287-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4287)

This repository resolves completely **Problem 6.8 (G. Mashevitzky)** from S. Bershadsky, S. Kublanovsky, and G. Mashevitzky, *The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory* ([arXiv:2604.04763](https://arxiv.org/abs/2604.04763), Section 6, lines 774–776):

> **Problem 6.8 (G. Mashevitzky):** Does there exist a variety of semigroups such that the class of its finite (or finitely generated) semigroups forms an elementary inclusive variety?

**Answer:** **Yes uniquely for the trivial variety $\mathbf{T}$** ($x_0 = x_1$), and **No for every nontrivial variety $\mathbf{V}$**:
1. For the trivial variety $\mathbf{T}$, every semigroup has size $1$, so $\mathrm{Fin}(\mathbf{T}) = \mathrm{FG}(\mathbf{T}) = \mathbf{T}$ is defined by the single finite identical inclusion $x_0 \,\hat{\in}\, \{x_1\}$ ($\forall x_0 \forall x_1,\, x_0 = x_1$) and forms an elementary inclusive variety (`trivialVariety_fin_isElementaryInclusive`, `trivialVariety_fg_isElementaryInclusive`).
2. For **every nontrivial variety** $\mathbf{V}$ (closed under subsemigroups, homomorphic images, and finite direct powers — including every nontrivial equational variety), neither $\mathrm{Fin}(\mathbf{V})$ nor $\mathrm{FG}(\mathbf{V})$ is elementary in first-order semigroup logic, so neither forms an elementary inclusive variety (`nontrivial_variety_fin_not_elementary_inclusive`, `nontrivial_variety_fg_not_elementary_inclusive`).

---

## Zenodo Archive

- **Version `v1.0.0` DOI:** [`10.5281/zenodo.24832107`](https://doi.org/10.5281/zenodo.24832107) ([Record 24832107](https://zenodo.org/records/24832107))
- **Concept DOI (all versions):** [`10.5281/zenodo.24832106`](https://doi.org/10.5281/zenodo.24832106)

## Proof Summary

1. **Finite nontrivial witness (`variety_has_finite_nontrivial`):** Given any nontrivial $S \in \mathbf{V}$ ($a \neq b$), either some non-idempotent $x \in S$ produces a finite cyclic subsemigroup of size $\ge 2$ or a parity quotient $(\mathbb{N}_+, +) \twoheadrightarrow (\mathbb{Z}/2\mathbb{Z}, +)$, or $S$ is a band and $\{a, b, ab, ba, aba, bab\}$ closes to a finite subband $F$ of size $2 \le |F| \le 6$. Hence all finite direct powers $F^{n+1}$ lie in $\mathrm{Fin}(\mathbf{V}) \subseteq \mathrm{FG}(\mathbf{V})$.
2. **Non-elementarity via ultraproducts (`los_models`, `ultraproduct_pow_not_isFinGen`):** Extending the Fréchet filter on $\mathbb{N}$ via Zorn's Lemma yields a non-principal ultrafilter $\mathcal{U}$ and ultraproduct $M = \prod_{n \in \mathbb{N}} F^{n+1} / \mathcal{U}$. By Łoś's Theorem, $M$ satisfies any first-order theory of $\mathrm{Fin}(\mathbf{V})$ or $\mathrm{FG}(\mathbf{V})$. Yet $(\mathbb{N} \to \mathrm{Bool})$ injects into $M$ because distinct Boolean sequences differ from some coordinate $k$ onward (cofinite in $\mathcal{U}$), contradicting countability of finitely generated semigroups via injective term encoding `encodeTerm` and Cantor's diagonal argument.

---

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [LyapinProb6_8.lean](LyapinProb6_8.lean) | Standalone pure Lean 4 (`v4.36.0`) formalization (1,294 lines, zero external imports) |
| [verify_all.py](verify_all.py) | Exact $FB_2$, quotient, term encoding, hygiene, and compiler verification suite (Python stdlib only) |
| [paper/lyapin_prob_6_8_inclusive_varieties.tex](paper/lyapin_prob_6_8_inclusive_varieties.tex) | Self-contained mathematical writeup |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.36.0` |
| [CITATION.cff](CITATION.cff), [.zenodo.json](.zenodo.json), [LICENSE](LICENSE) | Citation, Zenodo metadata, and MIT license |

---

## Lean 4 Formalization (`LyapinProb6_8.lean`)

Verified directly with `leanprover/lean4:v4.36.0` (exit code `0`, universe-polymorphic over any `Semigroup.{u}`, zero external imports, zero custom axioms):

```text
'LyapinProb6_8.trivialVariety_isElementaryInclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LyapinProb6_8.trivialVariety_fin_isElementaryInclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LyapinProb6_8.trivialVariety_fg_isElementaryInclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LyapinProb6_8.nontrivial_variety_fin_not_elementary_inclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LyapinProb6_8.nontrivial_variety_fg_not_elementary_inclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LyapinProb6_8.nontrivial_equational_variety_fin_not_elementary_inclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
'LyapinProb6_8.nontrivial_equational_variety_fg_not_elementary_inclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Reproducing the Checks

```bash
# 1. Verify the standalone Lean 4.36.0 formalization
elan run leanprover/lean4:v4.36.0 lean LyapinProb6_8.lean

# 2. Run the Python verification suite (stdlib only)
python verify_all.py
```
