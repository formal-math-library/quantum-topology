import Canon.Lemmas.Links3.Analysis.MulAbs
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The function `(x - c) * |x - c|` near `c`

This function is differentiable everywhere, but it is not smooth on any neighbourhood of `c`.
-/

open Set Filter
open scoped ContDiff

namespace Published3

/-- The function `(x - c) * |x - c|` is not smooth near `c`. -/
theorem not_contDiffOn_sub_mul_abs {c : ℝ} {s : Set ℝ} (hs : IsOpen s) (hc : c ∈ s) :
    ¬ ContDiffOn ℝ ∞ (fun x : ℝ => (x - c) * |x - c|) s := by
  intro h
  have h1 := (h.deriv_of_isOpen (m := ∞) hs (by simp)).differentiableOn (by simp) c hc
  have h2 : deriv (fun x : ℝ => (x - c) * |x - c|) = fun x => 2 * |x - c| :=
    funext fun x => ((hasDerivAt_mul_abs (x - c)).comp_sub_const x c).deriv
  rw [h2] at h1
  have h3 : DifferentiableAt ℝ (fun x => 2 * |x - c|) (0 + c) := by
    rw [zero_add]
    exact h1.differentiableAt (hs.mem_nhds hc)
  have h4 := DifferentiableAt.comp (0 : ℝ) (f := fun t : ℝ => t + c) h3
    (differentiableAt_id.add_const c)
  simp only [Function.comp_def, add_sub_cancel_right] at h4
  refine not_differentiableAt_abs_zero ((h4.const_mul (1 / 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_))
  ring

end Published3
