/-
Operators which are bounded below, and the method of continuity.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The method of continuity

An operator which is joined to an invertible one by operators which are bounded below is invertible.

## Main definition

* `FurtherProofs.InstantonKnot.IsBelow T`: the operator `T` is bounded below.

## Main result

* `FurtherProofs.InstantonKnot.isInvertible_of_isBelow`: **the method of continuity.**
-/

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The operator is bounded below. -/
def IsBelow (T : E →L[ℝ] F) : Prop := ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖

private theorem exists_norm_le (e : E ≃L[ℝ] F) : ∃ c > 0, ∀ x, ‖x‖ ≤ c * ‖e x‖ := by
  refine ⟨‖e.symm.toContinuousLinearMap‖ + 1, by positivity, fun x => ?_⟩
  have h := e.symm.toContinuousLinearMap.le_of_opNorm_le (lt_add_one _).le (e x)
  rwa [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h

/-- Isomorphisms do not matter for lower bounds. -/
theorem IsBelow.comp_comp {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {T : E →L[ℝ] F} (h : IsBelow T) (a : E' ≃L[ℝ] E)
    (b : F ≃L[ℝ] F') : IsBelow (b.toContinuousLinearMap ∘L T ∘L a.toContinuousLinearMap) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c₁, hc₁, h₁⟩ := exists_norm_le a
  obtain ⟨c₂, hc₂, h₂⟩ := exists_norm_le b
  refine ⟨c / (c₁ * c₂), by positivity, fun x => ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), mul_assoc]
  calc c * ‖x‖ ≤ c₁ * (c * ‖a x‖) :=
        (mul_le_mul_of_nonneg_left (h₁ x) hc.le).trans_eq (mul_left_comm ..)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((h _).trans (h₂ _)) hc₁.le

/-- **The method of continuity.** -/
theorem isInvertible_of_isBelow [CompleteSpace E] {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] {T : Z → E →L[ℝ] F} (hT : Continuous T) (h : ∀ z, IsBelow (T z)) {z₀ : Z}
    (h₀ : (T z₀).IsInvertible) (z : Z) : (T z).IsInvertible := by
  refine (((IsLocallyConstant.iff_eventually_eq fun z => (T z).IsInvertible).2
    fun z => ?_).apply_eq_of_preconnectedSpace z z₀).mpr h₀
  obtain ⟨c, hc, h1⟩ := h z
  filter_upwards [hT.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hc))] with y hy
  replace hy : ‖T y - T z‖ < c / 2 := (dist_eq_norm _ _).symm.trans_lt hy
  have h2 (x : E) : c / 2 * ‖x‖ ≤ ‖T y x‖ := by
    have h3 := norm_sub_norm_le (T z x) (T y x)
    have h4 := (T y - T z).le_of_opNorm_le hy.le x
    rw [sub_apply, norm_sub_rev] at h4
    linarith [h1 x]
  exact propext ⟨fun h' => isInvertible_of_norm_sub_lt h' h2 (by rwa [norm_sub_rev]),
    fun h' => isInvertible_of_norm_sub_lt h' h1 (hy.trans (half_lt_self hc))⟩

end FurtherProofs.InstantonKnot
