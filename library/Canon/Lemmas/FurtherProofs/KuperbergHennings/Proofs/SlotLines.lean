/-
The functions which bend vertical lines to a slit.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lines which bend to a slit

A plane with a round hole of radius `1` about the origin is cut along the slit which goes down from
the hole.  Vertical lines are bent, so that those beside the hole end on the slit: the line `X` is at
the height `η` at the distance `slotRoot ε X η` from the vertical axis.  Lines with `|X| ≥ 9` and all
lines above the middle of the hole stay vertical.

## Main definitions

* `FurtherProofs.KuperbergHennings.ramp`: the integral of the smooth transition.
* `FurtherProofs.KuperbergHennings.slotRoot`, `slotGap`: the distance from the axis, and a function
  which is positive before the line reaches the slit.
* `FurtherProofs.KuperbergHennings.rayPos`: lines which come out of the point `(0, 1)` and become
  vertical.
-/

open scoped ContDiff Topology
open Filter Set
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-! ### The integral of the smooth transition -/

/-- The integral of the smooth transition, a smooth version of the positive part. -/
def ramp (v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..v, smoothTransition t

theorem hasDerivAt_ramp (v : ℝ) : HasDerivAt ramp (smoothTransition v) v :=
  intervalIntegral.integral_hasDerivAt_right (smoothTransition.continuous.intervalIntegrable _ _)
    smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    smoothTransition.continuous.continuousAt

theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun v => (hasDerivAt_ramp v).differentiableAt, ?_⟩
  rw [show deriv ramp = smoothTransition from funext fun v => (hasDerivAt_ramp v).deriv]
  exact smoothTransition.contDiff

theorem monotone_ramp : Monotone ramp :=
  monotone_of_deriv_nonneg (fun v => (hasDerivAt_ramp v).differentiableAt) fun v => by
    rw [(hasDerivAt_ramp v).deriv]
    exact smoothTransition.nonneg v

theorem ramp_zero : ramp 0 = 0 := by
  rw [ramp, intervalIntegral.integral_same]

theorem ramp_of_nonpos {v : ℝ} (hv : v ≤ 0) : ramp v = 0 := by
  rw [ramp, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro t ht
  rw [uIcc_of_ge hv] at ht
  exact smoothTransition.zero_of_nonpos ht.2

theorem ramp_nonneg (v : ℝ) : 0 ≤ ramp v := by
  rcases le_total v 0 with hv | hv
  · rw [ramp_of_nonpos hv]
  · exact ramp_zero.symm.trans_le (monotone_ramp hv)

/-- The difference of the identity and the ramp increases. -/
theorem monotone_sub_ramp : Monotone fun v => v - ramp v :=
  monotone_of_deriv_nonneg (fun v => differentiableAt_id.sub (hasDerivAt_ramp v).differentiableAt)
    fun v => by
      rw [((hasDerivAt_id' v).fun_sub (hasDerivAt_ramp v)).deriv]
      exact sub_nonneg.2 (smoothTransition.le_one v)

theorem ramp_le {v : ℝ} (hv : 0 ≤ v) : ramp v ≤ v := by
  have h := monotone_sub_ramp hv
  simp only [ramp_zero] at h
  linarith

/-- From `1` on the ramp has slope `1`. -/
theorem ramp_of_one_le {v : ℝ} (hv : 1 ≤ v) : ramp v = ramp 1 + (v - 1) := by
  rw [ramp, ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (smoothTransition.continuous.intervalIntegrable _ _)
    (smoothTransition.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_congr (a := 1) (g := fun _ => (1 : ℝ)), intervalIntegral.integral_const,
    smul_eq_mul, mul_one, ramp]
  intro t ht
  rw [uIcc_of_le hv] at ht
  exact smoothTransition.one_of_one_le ht.1

theorem sub_one_le_ramp (v : ℝ) : v - 1 ≤ ramp v := by
  rcases le_total v 1 with hv | hv
  · exact (sub_nonpos.2 hv).trans (ramp_nonneg v)
  · rw [ramp_of_one_le hv]
    linarith [ramp_nonneg 1]

/-! ### Lines beside a slit -/

/-- The cut-off of the bending of the lines: `1` for `|X| ≤ 5` and `0` for `|X| ≥ 9`. -/
def slotCut (X : ℝ) : ℝ :=
  smoothTransition ((81 - X ^ 2) / 56)

/-- The squared half width of the family of lines which have ended above the height `η`. -/
def slotWidth (η : ℝ) : ℝ :=
  3 * (ramp (1 - 2 * η) / 2 - ramp (-4 / 3 - η))

/-- The distance from the axis at which the lines reach the slit, without the cut. -/
def slotSlack (ε η : ℝ) : ℝ :=
  ε * ramp (-1 - η)

/-- The distance from the axis of the line `X` at the height `η`. -/
def slotRoot (ε X η : ℝ) : ℝ :=
  √(X ^ 2 - slotCut X * slotWidth η) - slotCut X * slotSlack ε η

/-- A function which is positive before the line `X` reaches the slit. -/
def slotGap (ε X η : ℝ) : ℝ :=
  slotCut X * (X ^ 2 - slotWidth η - slotSlack ε η ^ 2 + 2 * smoothTransition (2 * η) - 1)

/-- The speed at which the line `X` moves away from the axis when it goes up. -/
def slotSpeed (ε X η : ℝ) : ℝ :=
  slotCut X * (3 * (smoothTransition (1 - 2 * η) - smoothTransition (-4 / 3 - η)) /
    (2 * √(X ^ 2 - slotCut X * slotWidth η)) + ε * smoothTransition (-1 - η))

/-! ### Lines which come out of a point -/

/-- The height at which the straight line with the label `q.1` is where the turned line is at the
height `q.2`. -/
def rayTurn (q : ℝ × ℝ) : ℝ :=
  q.2 + ramp (50 * (2 / 5 * (19 / 20 - q.1 ^ 2) - q.2)) / 50

/-- The lines which come out of the point `(0, 1)` and become vertical further down: the first
coordinate of the line `q.1` at the height `q.2`. -/
def rayPos (q : ℝ × ℝ) : ℝ :=
  q.1 * (1 - rayTurn q)

end FurtherProofs.KuperbergHennings

end
