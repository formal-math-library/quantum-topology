/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Verlinde.Basic

/-!
# The fusion matrices of the small representations

Let `C` be the Cartan datum of a simple Lie algebra and `k` a level.  The fusion of the labels of
level `k` with a minuscule weight, and with the highest short root, is a count of weights.  These
matrices connect all labels, so that a positive common eigenvector of them is unique up to a factor.

* `FurtherProofs.LevelVacua.minusculeFusion`: the fusion matrix of a minuscule weight.
* `FurtherProofs.LevelVacua.shortRootFusion`: the fusion matrix of the highest short root.
* `FurtherProofs.LevelVacua.smallFusion`: the set of these matrices that belong to labels of
  level `k`.
-/

noncomputable section

open QuantumGroup

namespace FurtherProofs.LevelVacua

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ)

/-- The labels of level `k`: the dominant weights of level at most `k`. -/
abbrev Label : Type _ :=
  {x // x ∈ Verlinde.levelWeights C k}

open Classical in
/-- The fusion matrix of a minuscule weight `ω` on the labels of level `k`: the entry at `x` and
`y` is one when `y - x` is conjugate to `ω` under the Weyl group, and zero otherwise. -/
def minusculeFusion (ω : I → ℤ) : Matrix (Label C k) (Label C k) ℤ :=
  fun x y => if ∃ w ∈ C.weylGroup, y.1 - x.1 = w ω then 1 else 0

open Classical in
/-- The fusion matrix of the highest short root on the labels of level `k`.  Off the diagonal the
entry at `x` and `y` is one when `y - x` is a short root, and zero otherwise.  On the diagonal it is
the number of the short simple roots `α_i` with `⟨x, α_i^∨⟩ ≠ 0`, less one when all roots have the
same length and `x` lies on the upper wall `⟨x, θ^∨⟩ = k`. -/
def shortRootFusion : Matrix (Label C k) (Label C k) ℤ :=
  fun x y =>
    if y = x then
      ((Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots ∧ x.1 i ≠ 0).card : ℤ) -
        if C.highestRoot ∈ C.shortRoots ∧ C.corootPairing C.highestRoot x.1 = k then 1 else 0
    else if ∃ β ∈ C.shortRoots, y.1 - x.1 = C.toWeight β then 1 else 0

/-- The fusion matrices of the minuscule fundamental weights and of the highest short root, as far
as these are labels of level `k`. -/
def smallFusion : Set (Matrix (Label C k) (Label C k) ℤ) :=
  {A | (∃ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = 1 ∧
      Pi.single i 1 ∈ Verlinde.levelWeights C k ∧ A = minusculeFusion C k (Pi.single i 1)) ∨
    (C.toWeight C.highestShortRoot ∈ Verlinde.levelWeights C k ∧ A = shortRootFusion C k)}

end FurtherProofs.LevelVacua
