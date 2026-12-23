/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Cluster.TorusPoint
import Canon.Lemmas.FurtherTheory.MiddleProduct.Translations

/-!
# The structure constants of `A_t` and the sections of the projection

The structure constants of `A_t` are sums of those of `A_prin` over the lifts of a point, weighted
by the values of the characters of `N` at `t`.  Another section of the projection `M° ⊕ N → M°`
multiplies each theta function by such a value, and the constants change accordingly.

## Main statements

* `FurtherTheory.MiddleProduct.hasAStructureConstant_iff_sum_lifts`: the finiteness of the sum is
  that of its non-zero summands.
* `FurtherTheory.MiddleProduct.hasAStructureConstant_change_section`: the change of the section.
-/

noncomputable section

open Filter Topology

namespace FurtherTheory.MiddleProduct

open Cluster Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}

/-- The structure constant of `A_t` is the weighted sum of finitely many non-zero structure
constants of `A_prin`: no separate condition on the pairs of broken lines is needed. -/
theorem hasAStructureConstant_iff_sum_lifts (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (t : Representation k (Multiplicative (ι → ℤ)) k) (σ : (ι → ℤ) → ι → ℤ)
    (p q r : ι → ℤ) (c : k) :
    𝔇.HasAStructureConstant h p q r c t σ ↔
      ∃ β : (ι → ℤ) →₀ k,
        (∀ n : ι → ℤ, 𝔇.HasStructureConstant (Sum.elim d d)
          (dualBasisPoint (Sum.elim d d) (Sum.elim p (σ p)))
          (dualBasisPoint (Sum.elim d d) (Sum.elim q (σ q)))
          (dualBasisPoint (Sum.elim d d) (Sum.elim r n)) (β n)) ∧
        (β.sum fun n b => t (.ofAdd (n - σ r)) b) = c := by
  refine ⟨fun ⟨β, hβ, _, hc⟩ => ⟨β, hβ, hc⟩, fun ⟨β, hβ, hc⟩ =>
    ⟨β, hβ, ⟨β.support, fun n hn => ?_⟩, hc⟩⟩
  exact eventually_brokenLinePairs_eq_empty h (wallExponent_principal_injective B d)
    (isMultiplierExponent_dualBasisPoint _ _) (isMultiplierExponent_dualBasisPoint _ _)
    (Finsupp.notMem_support_iff.1 hn ▸ hβ n)

/-- Another section of the projection multiplies the structure constant of `A_t` at `p`, `q`, `r`
by the value at `t` of the character by which it moves `p` and `q` against `r`. -/
theorem hasAStructureConstant_change_section {h : 𝔇.IsClusterDiagram (Sum.elim d d)}
    {t : Representation k (Multiplicative (ι → ℤ)) k} {σ : (ι → ℤ) → ι → ℤ} {p q r : ι → ℤ} {c : k}
    (hc : 𝔇.HasAStructureConstant h p q r c t σ) (σ' : (ι → ℤ) → ι → ℤ) :
    𝔇.HasAStructureConstant h p q r
      (t (.ofAdd ((σ' p - σ p) + (σ' q - σ q) - (σ' r - σ r))) c) t σ' := by
  obtain ⟨β, hβ, rfl⟩ := (hasAStructureConstant_iff_sum_lifts h t σ p q r c).1 hc
  refine (hasAStructureConstant_iff_sum_lifts h t σ' p q r _).2
    ⟨β.equivMapDomain (Equiv.addRight (σ' p + σ' q - (σ p + σ q))), fun n => ?_, ?_⟩
  · rw [Finsupp.equivMapDomain_apply]
    set m := (Equiv.addRight (σ' p + σ' q - (σ p + σ q))).symm n with hm
    have e : n = m - (σ p + σ q) + (σ' p + σ' q) := by
      simp only [hm, Equiv.addRight_symm, Equiv.coe_addRight]
      abel
    have hn := hβ m
    rw [show m = m - (σ p + σ q) + (σ p + σ q) by abel, hasStructureConstant_lift_iff h] at hn
    rw [e, hasStructureConstant_lift_iff h]
    convert hn using 2
    abel
  · rw [Finsupp.sum_equivMapDomain, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← representation_add]
    congr 3
    simp only [Equiv.coe_addRight]
    abel

end FurtherTheory.MiddleProduct
