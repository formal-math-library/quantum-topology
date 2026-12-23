/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MiddleProduct.Existence

/-!
# The set `Θ` and the straight lines with principal coefficients

Two cluster diagrams of one seed have the same set `Θ`; every structure constant is a natural
number, and the straight lines make the one at the sum of the two exponents `1`.

## Main statements

* `FurtherTheory.thetaIndexSet_congr`: independence of the diagram.
* `FurtherTheory.exists_natCast_hasStructureConstant`: the constants are natural numbers and
  the constant at the sum of the two exponents is `1`.
-/

noncomputable section

open Filter Topology

namespace FurtherTheory

open Cluster Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}

variable {𝔇 𝔇' : ScatteringDiagram (principalCoefficientMatrix B d) k}

/-- The set `Θ` is the same for two cluster diagrams of one seed. -/
theorem thetaIndexSet_congr (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (h' : 𝔇'.IsClusterDiagram (Sum.elim d d)) : 𝔇.thetaIndexSet h = 𝔇'.thetaIndexSet h' := by
  have hinj := wallExponent_principal_injective B d
  ext m
  refine and_congr_right fun hm => forall₃_congr fun Q _ hQ => ?_
  have hQ' := IsGenericOn.of_linearIndependent hQ
  rw [h.finite_iff_finite_support_lineSum hinj hQ' hm,
    h'.finite_iff_finite_support_lineSum hinj hQ' hm]
  refine iff_of_eq (congrArg (fun f => Set.Finite (Function.support f)) (funext fun ν => ?_))
  rw [← coeff_lineSeries, ← coeff_lineSeries, h.lineSeries_eq h' m hQ']

/-- Every structure constant is a natural number, and at the sum of the two exponents it is `1`:
the straight lines. -/
theorem exists_natCast_hasStructureConstant (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (p q r : ι ⊕ ι → ℤ) :
    ∃ a : ℕ, 𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
      (dualBasisPoint (Sum.elim d d) q) (dualBasisPoint (Sum.elim d d) r) (a : k) ∧
      (r = p + q → a = 1) := by
  have hm := fun g : ι ⊕ ι → ℤ => isMultiplierExponent_dualBasisPoint (Sum.elim d d) g
  have hinj := wallExponent_principal_injective B d
  have hB := h.skew
  have hF := h.isConsistentFamily_rescale hB
  have hadd : dualBasisPoint (Sum.elim d d) (p + q) =
      dualBasisPoint (Sum.elim d d) p + dualBasisPoint (Sum.elim d d) q :=
    map_add (dualBasisHom _) _ _
  by_cases hr : ∃ ν, dualBasisPoint (Sum.elim d d) r = dualBasisPoint (Sum.elim d d) p +
      dualBasisPoint (Sum.elim d d) q + wallExponent (principalCoefficientMatrix B d) ν
  · obtain ⟨ν, hν⟩ := hr
    obtain ⟨a, ha⟩ := exists_productCoeff_eq_natCast (𝔇 := 𝔇.rescale (Sum.elim d d)) hB hF
      (fun x hx μ => h.exists_nat_lineSum hB (hm p) μ x (hx.isArrivalPoint _))
      (fun x hx μ => h.exists_nat_lineSum hB (hm q) μ x (hx.isArrivalPoint _)) ν
    refine ⟨a, hν ▸ ha ▸ h.hasStructureConstant_productCoeff hinj (hm p) (hm q) ν, fun e => ?_⟩
    rw [e, hadd] at hν
    obtain rfl : ν = 0 := hinj (by rwa [left_eq_add, ← wallExponent_zero
      (principalCoefficientMatrix B d)] at hν)
    refine Nat.cast_injective (R := k) ?_
    rw [← ha, productCoeff, MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_lineSeries, coeff_lineSeries,
      lineSum_eq_one_of_zero, lineSum_eq_one_of_zero, one_mul, Nat.cast_one]
  · push Not at hr
    refine ⟨0, by simpa using h.hasStructureConstant_zero (hm p) (hm q) hr, fun e => ?_⟩
    exact absurd (by rw [e, hadd, wallExponent_zero, add_zero]) (hr 0)

end FurtherTheory

end
