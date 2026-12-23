/-
Smooth steps between two real numbers.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth steps

`Knot.smoothStep a b` is a smooth function of a real variable that is `0` up to `a` and `1` from `b`
on, with values between `0` and `1`.
-/

open scoped ContDiff

namespace Knot

/-- A smooth monotone function that is `0` up to `a` and `1` from `b` on. -/
noncomputable def smoothStep (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

theorem contDiff_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem smoothStep_nonneg (a b t : ℝ) : 0 ≤ smoothStep a b t := Real.smoothTransition.nonneg _

theorem smoothStep_le_one (a b t : ℝ) : smoothStep a b t ≤ 1 := Real.smoothTransition.le_one _

theorem smoothStep_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : smoothStep a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hab).le)

theorem smoothStep_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : smoothStep a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub ht le_rfl))

theorem monotone_smoothStep {a b : ℝ} (hab : a < b) : Monotone (smoothStep a b) :=
  Real.smoothTransition.monotone.comp fun _ _ h =>
    div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (sub_pos.2 hab).le

end Knot
