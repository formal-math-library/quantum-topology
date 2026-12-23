/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.QuantumGroup.Yangian

/-!
# Highest weight vectors of a Yangian are not zero

A highest weight vector is not zero.  In a module that is not zero this follows from the other
conditions, as the vector generates the module.

## Main results

* `QuantumGroup.Yangian.isHighestWeightVector_iff`: the conditions without `v ≠ 0`.
* `QuantumGroup.Yangian.hasDrinfeldPolynomials_iff`: the same for the Drinfeld polynomials.
-/

noncomputable section

namespace QuantumGroup.Yangian

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]

/-- A vector that generates the module, that every `x^+_{i,r}` kills and on which the `ξ_{i,r}` act
by numbers is a highest weight vector exactly when the module is not zero. -/
theorem isHighestWeightVector_iff {c : I → ℕ → ℂ} {v : V} :
    IsHighestWeightVector C ħ c v ↔ Nontrivial V ∧ (∀ i r, x C ħ true i r • v = 0) ∧
      (∀ i r, xi C ħ i r • v = c i r • v) ∧ Submodule.span (Yangian C ħ) {v} = ⊤ := by
  refine and_congr_left fun ⟨_, _, h⟩ => ⟨fun hv => ⟨v, 0, hv⟩, fun _ hv => ?_⟩
  rw [hv, Submodule.span_zero_singleton] at h
  exact bot_ne_top h

/-- For `ħ ≠ 0` the Drinfeld polynomials of a module that is not zero belong to the eigenvalues of a
vector with the other conditions of a highest weight vector: it is not zero of itself. -/
theorem hasDrinfeldPolynomials_iff [Nontrivial V] (hħ : ħ ≠ 0) {P : I → Polynomial ℂ} :
    HasDrinfeldPolynomials C ħ V P ↔ ∃ (c : I → ℕ → ℂ) (v : V), (∀ i r, x C ħ true i r • v = 0) ∧
      (∀ i r, xi C ħ i r • v = c i r • v) ∧ Submodule.span (Yangian C ħ) {v} = ⊤ ∧
      ∀ i, IsDrinfeldPolynomial ħ (C.d i) (c i) (P i) := by
  simp only [HasDrinfeldPolynomials, isHighestWeightVector_iff, hħ, ne_eq, not_false_eq_true,
    true_and, ‹Nontrivial V›, and_assoc]

end QuantumGroup.Yangian
