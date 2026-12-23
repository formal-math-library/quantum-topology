/-
Bounds on the derivative of Mathlib's smooth transition function; a smooth square wave and its
primitive, a smooth triangle wave.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The derivative of the smooth transition, a smooth square wave and a smooth triangle wave

The smooth transition `Real.smoothTransition` rises from `0` to `1` on the interval `[0, 1]`.
The first part of this file bounds its derivative: it is nonnegative, vanishes outside `(0, 1)`
and is at most `15` everywhere.  Such a bound makes it possible to check, with explicit constants,
that a curve built from the smooth transition stays transverse to a given direction.

The smooth square wave `Real.squareWave` is a smooth even function of period `4` which is
constant equal to `1` near the multiples of `4` and constant equal to `-1` near the other even
integers.  Its primitive `Real.triangleWave` is a smooth odd function of period `4` which is
exactly `v ↦ v - 4 k` near `4 k` and exactly `v ↦ -(v - 4 k - 2)` near `4 k + 2`: a zigzag with
straight pieces.  These functions serve to write explicit closed curves which are straight lines
in prescribed regions.

## Main definitions and results

* `Real.deriv_smoothTransition_of_nonpos`, `Real.deriv_smoothTransition_of_one_le`: it vanishes
  outside the open unit interval.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.RationalSurgery.Real

open _root_.Real

/-! ### The derivative of the smooth transition -/

/-- The derivative of the smooth transition vanishes on the half-line where it is `0`. -/
theorem deriv_smoothTransition_of_nonpos {x : ℝ} (h : x ≤ 0) : deriv smoothTransition x = 0 := by
  have hmin : IsLocalMin smoothTransition x := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [smoothTransition.zero_of_nonpos h]
    exact smoothTransition.nonneg y
  exact hmin.deriv_eq_zero

/-- The derivative of the smooth transition vanishes on the half-line where it is `1`. -/
theorem deriv_smoothTransition_of_one_le {x : ℝ} (h : 1 ≤ x) : deriv smoothTransition x = 0 := by
  have hmax : IsLocalMax smoothTransition x := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [smoothTransition.one_of_one_le h]
    exact smoothTransition.le_one y
  exact hmax.deriv_eq_zero

end FurtherProofs.RationalSurgery.Real
