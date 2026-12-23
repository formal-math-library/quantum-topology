/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Expansions of functions with parameters

The functions with parameters on the overlap of two charts of a curve are determined by their
expansions at the point outside the first chart, and those without pole are defined on the second
chart.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Disc.exists_res₁_eq`: functions without pole.
* `ClassicalLanglands.Picard.TwoChartCurve.Disc.expand_injective`
-/

noncomputable section

open TensorProduct LaurentSeries

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace ClassicalLanglands.Picard.TwoChartCurve.Disc

variable {C : TwoChartCurve ℂ} (E : C.Disc) {R : Type} [CommRing R] [Algebra ℂ R]

/-- The coefficients of the expansion of a pure tensor. -/
theorem coeff_expand_tmul (r : R) (a : C.A) (n : ℤ) :
    (expand E.exp R (r ⊗ₜ a)).coeff n = (E.exp a).coeff n • r := by
  rw [expand_tmul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm,
    Algebra.smul_def]
  rfl

/-- The coefficients of a function with parameters in a basis of the parameters. -/
theorem coeff_exp_eq_zero {J : Type*} (b : Module.Basis J ℂ R) {c : J →₀ C.A} {n : ℤ}
    (h : (expand E.exp R (c.sum fun j a => b j ⊗ₜ a)).coeff n = 0) (j : J) :
    (E.exp (c j)).coeff n = 0 := by
  rw [Finsupp.sum, map_sum, HahnSeries.coeff_sum] at h
  simp only [coeff_expand_tmul] at h
  have h2 := linearIndependent_iff.1 b.linearIndependent
    (c.mapRange (fun a => (E.exp a).coeff n) (by rw [map_zero, HahnSeries.coeff_zero])) (by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index fun j => zero_smul ℂ (b j)]
      exact h)
  simpa using DFunLike.congr_fun h2 j

/-- Functions with parameters whose expansion has no pole are defined on the second chart. -/
theorem exists_res₁_eq {z : R ⊗[ℂ] C.A} (h : ∀ n < 0, (expand E.exp R z).coeff n = 0) :
    ∃ y, C.res₁ R y = z := by
  let b := Module.Basis.ofVectorSpace ℂ R
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  have hc : ∀ j, ∃ a, C.i₁ a = c j := fun j => (E.mem_range_iff _).2 fun n hn =>
    E.coeff_exp_eq_zero b (h n hn) j
  choose a ha using hc
  refine ⟨∑ j ∈ c.support, b j ⊗ₜ a j, ?_⟩
  rw [map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← ha j]
    exact Algebra.TensorProduct.map_tmul ..

/-- Expansions with parameters are injective if those without parameters are. -/
theorem expand_injective (hE : Function.Injective E.exp) :
    Function.Injective (expand E.exp R) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  let b := Module.Basis.ofVectorSpace ℂ R
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  have hc (j) : c j = 0 := hE <| (map_zero E.exp).symm ▸ HahnSeries.ext (funext fun n =>
    E.coeff_exp_eq_zero b (by rw [hz, HahnSeries.coeff_zero]) j)
  exact Finset.sum_eq_zero fun j _ =>
    (congrArg (b j ⊗ₜ[ℂ] ·) (hc j)).trans (TensorProduct.tmul_zero _ _)

end ClassicalLanglands.Picard.TwoChartCurve.Disc
