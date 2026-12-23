/-
Extension of a smooth map on an annulus to the punctured ball, along the rays.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extension over a punctured ball

A smooth map on the annulus `r < ‖x‖ < R` extends smoothly to the punctured ball, without
changing it for `ρ ≤ ‖x‖` and without new values: one composes it with a retraction of the
punctured ball into the annulus along the rays.  This extends bundle isomorphisms defined away
from small balls around finitely many points to the complement of the points.

## Main results

* `GaugePatching.exists_extension_punctured`: the extension.
-/

open Set
open scoped ContDiff

namespace GaugePatching

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth map on the annulus `r < ‖x‖ < R` with values in `S` agrees for `ρ ≤ ‖x‖` with a
smooth map on the punctured ball with values in `S`. -/
theorem exists_extension_punctured {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    {u : E → F} (hu : ContDiffOn ℝ ∞ u {x | r < ‖x‖ ∧ ‖x‖ < R}) {S : Set F}
    (hS : ∀ x, r < ‖x‖ → ‖x‖ < R → u x ∈ S) :
    ∃ v : E → F, ContDiffOn ℝ ∞ v {x | x ≠ 0 ∧ ‖x‖ < R} ∧
      (∀ x, x ≠ 0 → ‖x‖ < R → v x ∈ S) ∧ ∀ x, ρ ≤ ‖x‖ → v x = u x := by
  set a := (r + ρ) / 2 with ha
  have hra : r < a := by rw [ha]; linarith
  have haρ : a < ρ := by rw [ha]; linarith
  set len : ℝ → ℝ := fun t => a + (t - a) * Real.smoothTransition ((t - a) / (ρ - a)) with hlen
  have hbound : ∀ t, t < R → r < len t ∧ len t < R := by
    intro t ht
    simp only [hlen]
    rcases le_or_gt t a with h | h
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero]
      constructor <;> linarith
    · have h0 := Real.smoothTransition.nonneg ((t - a) / (ρ - a))
      have h1 := Real.smoothTransition.le_one ((t - a) / (ρ - a))
      constructor <;> nlinarith
  have hlensm : ContDiff ℝ ∞ len :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hw : ∀ x : E, x ≠ 0 → ‖x‖ < R → r < ‖(len ‖x‖ / ‖x‖) • x‖ ∧
      ‖(len ‖x‖ / ‖x‖) • x‖ < R := by
    intro x hx hxR
    have hpos : 0 < len ‖x‖ := lt_of_le_of_lt hr (hbound _ hxR).1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpos.le (norm_nonneg x)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
    exact hbound _ hxR
  refine ⟨fun x => u ((len ‖x‖ / ‖x‖) • x), ?_, fun x hx hxR => hS _ (hw x hx hxR).1
    (hw x hx hxR).2, fun x hx => ?_⟩
  · refine hu.comp (fun x hx => ?_) fun x hx => hw x hx.1 hx.2
    exact ((((hlensm.contDiffAt).comp x (contDiffAt_norm ℝ hx.1)).div (contDiffAt_norm ℝ hx.1)
      (norm_ne_zero_iff.2 hx.1)).smul contDiffAt_id).contDiffWithinAt
  · show u ((len ‖x‖ / ‖x‖) • x) = u x
    rw [hlen]
    simp only
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), mul_one,
      add_sub_cancel, div_self (by linarith : ‖x‖ ≠ 0), one_smul]

end GaugePatching
