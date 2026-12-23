/-
A smooth bump on the line.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A smooth bump on the line

* `GaugeAnalysis.TorusTrajectory.unitBump`: the bump `S (t + 1) - S t`, `S` the smooth transition.
* `GaugeAnalysis.TorusTrajectory.contDiff_unitBump`: the bump is smooth.
* `GaugeAnalysis.TorusTrajectory.unitBump_eq_zero`: the bump is supported in `[-1, 1]`.
* `GaugeAnalysis.TorusTrajectory.eq_of_axis_coords`: a point is determined by its coordinates along and
  across an axis.
-/

open scoped ContDiff
open MeasureTheory Set

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The bump `S (t + 1) - S t`, `S` the smooth transition. -/
def unitBump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

/-- The bump is smooth. -/
theorem contDiff_unitBump : ContDiff ℝ ∞ unitBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub Real.smoothTransition.contDiff

/-- The bump is supported in `[-1, 1]`. -/
theorem unitBump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : unitBump t = 0 := by
  rcases le_abs.1 ht with h | h
  · rw [unitBump, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]
  · rw [unitBump, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- A point is determined by its coordinates along and across an axis. -/
theorem eq_of_axis_coords {a : Fin 3} {w w' : EuclideanSpace ℝ (Fin 3)} (h0 : w a = w' a)
    (h1 : w (a + 1) = w' (a + 1)) (h2 : w (a + 2) = w' (a + 2)) : w = w' := by
  refine PiLp.ext fun i => ?_
  rcases (by decide : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2) a i with rfl | rfl | rfl
  exacts [h0, h1, h2]

end GaugeAnalysis.TorusTrajectory

end
