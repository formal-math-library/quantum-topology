/-
Smooth steps between two radii.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth steps

Monotone smooth steps from `0` to `1` between two given values, used as radial profiles.

## Main definitions

* `Knot.AlexanderOne.ramp`
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace Knot.AlexanderOne

/-- The smooth step from `0` at `α` to `1` at `β`. -/
def ramp (α β r : ℝ) : ℝ := smoothTransition ((r - α) / (β - α))

/-- Steps are smooth. -/
theorem contDiff_ramp (α β : ℝ) : ContDiff ℝ ∞ (ramp α β) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

variable {α β r : ℝ}

/-- A step vanishes before it starts. -/
theorem ramp_of_le (h : α < β) (hr : r ≤ α) : ramp α β r = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- A step is one when it has ended. -/
theorem ramp_of_ge (h : α < β) (hr : β ≤ r) : ramp α β r = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- A step is positive once started. -/
theorem ramp_pos (h : α < β) (hr : α < r) : 0 < ramp α β r :=
  smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))

/-- A step is below one before its end. -/
theorem ramp_lt_one (h : α < β) (hr : r < β) : ramp α β r < 1 :=
  smoothTransition.lt_one_of_lt_one ((div_lt_one (by linarith)).2 (by linarith))

/-- Steps increase. -/
theorem monotone_ramp (h : α < β) : Monotone (ramp α β) := fun x y hxy =>
  smoothTransition.monotone (by gcongr)

end Knot.AlexanderOne
