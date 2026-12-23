/-
A bounded time on the line.
-/
import Canon.Lemmas.Manifold.HalfLineShrink

/-!
# A bounded time

The line is mapped to a bounded interval by a function which is the identity near zero.

## Main definitions

* `FurtherProofs.PropertyP.tubeTime`: a bounded time.
-/

open scoped ContDiff
open SmoothReparam

noncomputable section

namespace FurtherProofs.PropertyP

/-- A strictly increasing function with values between `-4` and `4` which is the identity on
`[-3, 3]`. -/
def tubeTime (t : ℝ) : ℝ := -(shrink 1 (-(shrink 1 (t - 11 / 4) + 11 / 4) - 11 / 4) + 11 / 4)

theorem contDiff_tubeTime : ContDiff ℝ ∞ tubeTime :=
  (((contDiff_shrink 1).comp ((((contDiff_shrink 1).comp (contDiff_id.sub contDiff_const)).add
    contDiff_const).neg.sub contDiff_const)).add contDiff_const).neg

theorem deriv_tubeTime_pos (t : ℝ) : 0 < deriv tubeTime t := by
  have h (t) := ((contDiff_shrink 1).differentiable (by simp) t).hasDerivAt
  have h1 := ((h (t - 11 / 4)).comp_sub_const t (11 / 4)).add_const (11 / 4)
  have h2 := (((h _).comp t (h1.neg.sub_const (11 / 4))).add_const (11 / 4)).neg
  have h3 : deriv tubeTime t = _ := h2.deriv
  rw [h3, mul_neg, neg_neg]
  exact mul_pos (deriv_shrink_pos one_pos _) (deriv_shrink_pos one_pos _)

theorem strictMono_tubeTime : StrictMono tubeTime := strictMono_of_deriv_pos deriv_tubeTime_pos

theorem tubeTime_eq_self {t : ℝ} (ht : |t| ≤ 3) : tubeTime t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [tubeTime, shrink_of_le (t := t - 11 / 4) one_pos (by linarith),
    shrink_of_le one_pos (by linarith)]
  ring

theorem abs_tubeTime_lt (t : ℝ) : |tubeTime t| < 4 := by
  have h1 := shrink_lt one_pos (t - 11 / 4)
  refine abs_lt.2 ⟨?_, ?_⟩
  · have h2 := shrink_lt one_pos (-(shrink 1 (t - 11 / 4) + 11 / 4) - 11 / 4)
    rw [tubeTime]
    linarith
  · rcases le_total (-(shrink 1 (t - 11 / 4) + 11 / 4) - 11 / 4) 0 with h2 | h2
    · rw [tubeTime, shrink_of_le (t := -(shrink 1 (t - 11 / 4) + 11 / 4) - 11 / 4) one_pos
        (by linarith)]
      linarith
    · have h3 := shrink_nonneg one_pos h2
      rw [tubeTime]
      linarith

end FurtherProofs.PropertyP
