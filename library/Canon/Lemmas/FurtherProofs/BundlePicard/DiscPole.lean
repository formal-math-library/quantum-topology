/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Disc
import Canon.Lemmas.FurtherProofs.BasicBundle.DiscPlace
import Canon.Lemmas.FurtherProofs.BundlePicard.PlaceExpansions

/-!
# Coordinates in which a function is a simple pole

The expansions of the functions of a curve at a point can be taken in powers of the inverse of a
function with a simple pole there.  The orders of the expansions do not change.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Disc.exists_pole`: **coordinates with a given pole.**
-/

noncomputable section

open AlgebraicSet CurveField CurveField.Complex StackVerlinde.Bridge LaurentSeries
open ClassicalLanglands.Picard (TwoChartCurve)

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

/-- The order of a series. -/
theorem LaurentSeries.order_eq_of_mem_degreeGE {f : LaurentSeries ℂ} {m : ℤ} (h : f ∈ degreeGE m)
    (h' : f ∉ degreeGE (m + 1)) : f ≠ 0 ∧ f.order = m := by
  have h0 : f.coeff m ≠ 0 := fun h0 => h' fun n hn => by
    rcases (Int.lt_add_one_iff.1 hn).lt_or_eq with hn | rfl
    · exact h n hn
    · exact h0
  have hf : f ≠ 0 := fun hf => h0 (by rw [hf, HahnSeries.coeff_zero])
  exact ⟨hf, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) (not_lt.1 fun hlt =>
    HahnSeries.coeff_order_eq_zero.not.2 hf (h _ hlt))⟩

namespace ClassicalLanglands.Picard.TwoChartCurve.Disc

variable {C : TwoChartCurve ℂ} (E : C.Disc)

/-- **Coordinates in which a function is a simple pole**: expansions with the same orders, in powers
of the inverse of a function. -/
theorem exists_pole : ∃ (E' : C.Disc) (p : C.A), E'.exp p = HahnSeries.single (-1) 1 ∧
    ∀ a n, E'.exp a ∈ degreeGE n ↔ E.exp a ∈ degreeGE n := by
  obtain ⟨_, x, π, ε, hπ, hε, hexp, -⟩ := E.exists_place
  have hinj : Function.Injective (algebraMap C.A (FractionRing C.A)) := IsFractionRing.injective _ _
  have hmem (m : ℤ) : ∃ a, E.exp a ∈ degreeGE m ∧ E.exp a ∉ degreeGE (m + 1) := by
    obtain ⟨a, ha⟩ := E.exists_sub_mem (HahnSeries.single m 1) (m + 1)
    refine ⟨a, ?_, fun h => ?_⟩
    · have h1 := add_mem (degreeGE_anti (Int.le_add_one le_rfl) ha) (single_mem_degreeGE m 1)
      rwa [sub_add_cancel] at h1
    · have h1 := sub_mem h ha m (lt_add_one m)
      rw [sub_sub_cancel, HahnSeries.coeff_single_same] at h1
      exact one_ne_zero h1
  obtain ⟨p, hp, hp'⟩ := hmem (-1)
  have hp0 : algebraMap C.A (FractionRing C.A) p ≠ 0 := fun h => hp' (by
    rw [← hexp, h, map_zero]
    exact zero_mem _)
  have hord : ord x.place (algebraMap C.A (FractionRing C.A) p) = -1 := by
    rw [← hexp, hε.mem_degreeGE_iff hπ hp0] at hp hp'
    omega
  obtain ⟨ε', hε'⟩ := exists_isExpansion x (π := (algebraMap C.A (FractionRing C.A) p)⁻¹) (by
    rw [ord_inv, hord, neg_neg])
  have hiff (a : C.A) (n : ℤ) :
      ε' (algebraMap C.A (FractionRing C.A) a) ∈ degreeGE n ↔ E.exp a ∈ degreeGE n := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, map_zero, map_zero]
    · have h0 := (map_ne_zero_iff _ hinj).2 ha
      rw [← hexp, hε'.mem_degreeGE_iff (by rw [ord_inv, hord, neg_neg]) h0,
        hε.mem_degreeGE_iff hπ h0]
  have hεp : ε' (algebraMap C.A (FractionRing C.A) p) = HahnSeries.single (-1) 1 := by
    have h1 := hε'.map_self
    rw [map_inv₀] at h1
    rw [← inv_inv (ε' _), h1]
    exact inv_eq_of_mul_eq_one_right (unitT ℂ).val_inv
  refine ⟨{
    exp := { ε'.comp (algebraMap C.A (FractionRing C.A)) with
      commutes' := fun c => (congrArg ε' (IsScalarTower.algebraMap_apply ℂ C.A _ c).symm).trans
        ((hε'.map_const c).trans (HahnSeries.ofPowerSeries_C c).symm) }
    mem_range_iff := fun a => (E.mem_range_iff a).trans (hiff a 0).symm
    exists_sub_mem := exists_sub_mem_degreeGE (ε'.comp (algebraMap C.A (FractionRing C.A)))
      (fun r => ⟨algebraMap ℂ C.A r,
        (congrArg ε' (IsScalarTower.algebraMap_apply ℂ C.A _ r).symm).trans (hε'.map_const r)⟩)
      fun m => ?_
    exists_eq_X_mul := ⟨1, p, fun h => hp0 (by rw [h, map_zero]), ?_⟩ }, p, hεp, hiff⟩
  · obtain ⟨a, ha, ha'⟩ := hmem m
    exact ⟨a, order_eq_of_mem_degreeGE ((hiff a m).2 ha) ((hiff a (m + 1)).not.2 ha')⟩
  · refine (congrArg ε' (map_one _)).trans ((map_one ε').trans ?_)
    exact (unitT ℂ).val_inv.symm.trans (congrArg (HahnSeries.single 1 1 * ·) hεp.symm)

end ClassicalLanglands.Picard.TwoChartCurve.Disc
