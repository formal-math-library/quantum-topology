/-
A class of weight of the grid complex of a knot from a cycle of the sum of all rectangles.
-/
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.UnitIteration
import Canon.Lemmas.Grid.UnitLevelClass
import Canon.Lemmas.Grid.UnitMirror
import Canon.Lemmas.Grid.Weight.Universal

/-!
# Weight classes from cycles without marks

In the basis of the grid states the differential with all variables equal to one is the sum of
all empty rectangles, which sees no marks.  A cycle of it that does not bound and lies on states
with `M - t A ≥ b` gives a class of weight at most `-b / 2` for `t` in `(0, 1]`.

## Main results

* `Grid.Diagram.unitBasis_repr_unitDiff`: the differential with all variables equal to one.
* `Grid.Diagram.hasWeightClass_of_cycle`.
-/

open Finset

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- With all variables equal to one the differential is the sum of all empty rectangles. -/
theorem unitBasis_repr_unitDiff (G : Diagram n) (u : UnitChains n univ) :
    (unitBasis n).repr (G.unitDiff univ u) = rectSum n ((unitBasis n).repr u) := by
  refine LinearMap.congr_fun (f := (unitBasis n).repr.toLinearMap ∘ₗ G.unitDiff univ)
    (g := rectSum n ∘ₗ (unitBasis n).repr.toLinearMap)
    ((unitBasis n).ext fun x => Finsupp.ext fun y => ?_) u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, unitBasis_apply]
  rw [← unitBasis_apply x, Module.Basis.repr_self, unitBasis_apply, unitDiff_univ_repr,
    rectSum_single, Finsupp.finsetSum_apply, ← filter_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

/-- **Weight classes from cycles without marks.**  For a grid diagram of a knot and `t` in
`(0, 1]`, a cycle of all empty rectangles that does not bound, supported on states with
`M - t A ≥ b`, gives a class of weight at most `-b / 2`. -/
theorem hasWeightClass_of_cycle (G : Diagram n) (hG : ∀ i j, G.comp i = G.comp j) (m : Fin n)
    {t b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {v : Equiv.Perm (Fin n) →₀ ZMod 2}
    (hv : rectSum n v = 0) (hne : v ∉ LinearMap.range (rectSum n))
    (hb : ∀ z, v z ≠ 0 → b ≤ (G.maslov z : ℝ) - t * G.totalAlexander z) :
    G.HasWeightClass m t (-b / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := two_le_of_column G m; omega⟩
  have ht' : t ∈ Set.Icc (0 : ℝ) 2 := ⟨ht.1.le, ht.2.trans one_le_two⟩
  have h : Homology.HasClassBelowLevel (G.unitDiff univ) (G.weightLevel t univ) (-b / 2) := by
    refine ⟨(unitBasis (k + 2)).repr.symm v, ?_, ?_, fun ⟨u, hu⟩ =>
      hne ⟨(unitBasis (k + 2)).repr u, ?_⟩⟩
    · refine (G.mem_weightLevel_univ_iff t _ _).2 fun x hx => ?_
      rw [LinearEquiv.apply_symm_apply] at hx
      linarith [hb x hx]
    · refine (unitBasis (k + 2)).repr.injective ?_
      rw [unitBasis_repr_unitDiff, LinearEquiv.apply_symm_apply, hv, map_zero]
    · rw [← unitBasis_repr_unitDiff G u, hu, LinearEquiv.apply_symm_apply]
  rw [G.hasClassBelowLevel_univ_iff ht'
      (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) _) hG m,
    min_eq_left (mul_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [ht.2])), sub_zero] at h
  exact (G.hasWeightClass_iff_hasClassBelowLevel m ht' _).2 h

end Diagram

end Grid
