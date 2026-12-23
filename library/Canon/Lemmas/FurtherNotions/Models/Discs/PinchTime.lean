/-
The time along which a circle dies and is born again.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Profiles
import Canon.Lemmas.FurtherNotions.Models.Twist.Saddle.Trace

/-!
# The death and rebirth of a circle

The circle of radius `3 / 5` shrinks along the profile of the neck and disappears.  The pinch time
runs this move forth and back: between the heights `- 4 / 5` and `4 / 5` the square of the radius
is that of the two model discs, as far as these have points.

## Main definitions and results

* `StatementNotions.pinchTime`: the time over the height.
* `StatementNotions.profile_pinchTime`: the circles are those of the discs.
* `StatementNotions.isTimeProfile_pinchTime`: a move may be run along the pinch time.
-/

open scoped ContDiff Topology
open Set Filter Real
open Lasagna.TubeNeck (profile)
open FoamCat.KirbyColour (discDrop smoothAbs_eq discDrop_eq_zero one_lt_discDrop)

noncomputable section

namespace StatementNotions

/-- The identity from `(c + 1) / 10` on, smoothly cut to zero up to `c / 10`. -/
def ramp (c y : ℝ) : ℝ := y * smoothTransition (10 * y - c)

theorem contDiff_ramp (c : ℝ) : ContDiff ℝ ∞ (ramp c) :=
  contDiff_id.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem ramp_eq_zero {c y : ℝ} (h : 10 * y ≤ c) : ramp c y = 0 := by
  rw [ramp, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem ramp_eq_self {c y : ℝ} (h : c + 1 ≤ 10 * y) : ramp c y = y := by
  rw [ramp, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem ramp_nonneg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : 0 ≤ ramp c y := by
  rcases le_total (10 * y) c with h | h
  · rw [ramp_eq_zero h]
  · exact mul_nonneg (by linarith) (smoothTransition.nonneg _)

theorem ramp_le {c y : ℝ} (hy : 0 ≤ y) : ramp c y ≤ y :=
  mul_le_of_le_one_right hy (smoothTransition.le_one _)

theorem deriv_ramp_pos {c y : ℝ} (hc : 0 ≤ c) (h : c < 10 * y) : 0 < deriv (ramp c) y := by
  have hl : HasDerivAt (fun y : ℝ => 10 * y - c) (10 * 1) y :=
    ((hasDerivAt_id y).const_mul 10).sub_const c
  have hd : HasDerivAt (ramp c) (1 * smoothTransition (10 * y - c) +
      y * (deriv smoothTransition (10 * y - c) * (10 * 1))) y :=
    (hasDerivAt_id y).mul ((Lasagna.TwistModel.hasDerivAt_step _).comp y hl)
  rw [hd.deriv]
  have h1 := smoothTransition.pos_of_pos (show 0 < 10 * y - c by linarith)
  have h2 := Lasagna.TwistModel.deriv_step_nonneg (10 * y - c)
  have h3 : 0 ≤ y * (deriv smoothTransition (10 * y - c) * (10 * 1)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- The distance from zero, cut off up to `1 / 10`. -/
def cutAbs (v : ℝ) : ℝ := ramp 1 v + ramp 1 (-v)

theorem cutAbs_eq_zero {v : ℝ} (h : |v| ≤ 1 / 10) : cutAbs v = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [cutAbs, ramp_eq_zero (by linarith), ramp_eq_zero (by linarith), add_zero]

theorem cutAbs_eq_abs {v : ℝ} (h : 1 / 5 ≤ |v|) : cutAbs v = |v| := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h ⊢
    rw [cutAbs, ramp_eq_self (by linarith), ramp_eq_zero (by linarith), add_zero]
  · rw [abs_of_nonpos hv] at h ⊢
    rw [cutAbs, ramp_eq_zero (by linarith), ramp_eq_self (by linarith), zero_add]

theorem cutAbs_mem (v : ℝ) : cutAbs v ∈ Icc 0 |v| := by
  refine ⟨add_nonneg (ramp_nonneg zero_le_one _) (ramp_nonneg zero_le_one _), ?_⟩
  rcases le_total 0 v with hv | hv
  · rw [cutAbs, ramp_eq_zero (y := -v) (by linarith), add_zero, abs_of_nonneg hv]
    exact ramp_le hv
  · rw [cutAbs, ramp_eq_zero (y := v) (by linarith), zero_add, abs_of_nonpos hv]
    exact ramp_le (by linarith)

/-- The cut distance is not stationary where it is not zero. -/
theorem deriv_cutAbs_ne_zero {v : ℝ} (h : 1 / 10 < |v|) : deriv cutAbs v ≠ 0 := by
  have hr : ∀ y, HasDerivAt (ramp 1) (deriv (ramp 1) y) y := fun y =>
    ((contDiff_ramp 1).differentiable (by simp) y).hasDerivAt
  have h0 : ∀ y < (0 : ℝ), deriv (ramp 1) y = 0 := fun y hy => by
    refine (EventuallyEq.deriv_eq ?_).trans (deriv_const y (0 : ℝ))
    filter_upwards [gt_mem_nhds hy] with z hz using ramp_eq_zero (by linarith)
  have hd : HasDerivAt cutAbs (deriv (ramp 1) v + deriv (ramp 1) (-v) * -1) v :=
    (hr v).add ((hr (-v)).comp v (hasDerivAt_neg v))
  rw [hd.deriv]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h
    rw [h0 (-v) (by linarith), zero_mul, add_zero]
    exact (deriv_ramp_pos zero_le_one (by linarith)).ne'
  · rw [abs_of_nonpos hv] at h
    rw [h0 v (by linarith), zero_add, mul_neg_one]
    exact (neg_neg_of_pos (deriv_ramp_pos zero_le_one (by linarith))).ne

/-- **The pinch time** over a height: `0` from the distance `1` on and `1` up to `1 / 10`. -/
def pinchTime (v : ℝ) : ℝ := ramp 0 (1 - cutAbs v)

theorem contDiff_pinchTime : ContDiff ℝ ∞ pinchTime :=
  (contDiff_ramp 0).comp (contDiff_const.sub
    ((contDiff_ramp 1).add ((contDiff_ramp 1).comp contDiff_neg)))

theorem pinchTime_mem (v : ℝ) : pinchTime v ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ramp_nonneg le_rfl _, ?_⟩
  have h := (cutAbs_mem v).1
  rcases le_total 0 (1 - cutAbs v) with h' | h'
  · exact (ramp_le h').trans (by linarith)
  · rw [pinchTime, ramp_eq_zero (by linarith)]
    exact zero_le_one

theorem pinchTime_eq_zero {v : ℝ} (h : 1 ≤ |v|) : pinchTime v = 0 := by
  rw [pinchTime, cutAbs_eq_abs (by linarith), ramp_eq_zero (by linarith)]

theorem pinchTime_eq_one {v : ℝ} (h : |v| ≤ 1 / 10) : pinchTime v = 1 := by
  rw [pinchTime, cutAbs_eq_zero h, sub_zero, ramp_eq_self (by norm_num)]

/-- The pinch time stands still only at its ends. -/
theorem pinchTime_flat {v : ℝ} (h : deriv pinchTime v = 0) : pinchTime v = 0 ∨ pinchTime v = 1 := by
  have hc : HasDerivAt cutAbs (deriv cutAbs v) v :=
    (((contDiff_ramp 1).add ((contDiff_ramp 1).comp contDiff_neg)).differentiable (by simp)
      v).hasDerivAt
  have hd : HasDerivAt pinchTime (deriv (ramp 0) (1 - cutAbs v) * -deriv cutAbs v) v :=
    ((contDiff_ramp 0).differentiable (by simp) _).hasDerivAt.comp v (hc.const_sub 1)
  rw [hd.deriv, mul_eq_zero, neg_eq_zero] at h
  rcases le_or_gt (1 - cutAbs v) 0 with h1 | h1
  · exact .inl (ramp_eq_zero (by linarith))
  · refine .inr (pinchTime_eq_one (not_lt.1 fun h2 => deriv_cutAbs_ne_zero h2 ?_))
    exact h.resolve_left (deriv_ramp_pos le_rfl (by linarith)).ne'

/-- **The circles at the pinch time are those of the model discs.** -/
theorem profile_pinchTime {v : ℝ} (h : 1 / 5 ≤ |v|) :
    profile (1 / 5) (pinchTime v) = 9 / 25 * (1 - discDrop v) := by
  rw [pinchTime, cutAbs_eq_abs h]
  rcases le_total |v| (4 / 5) with h' | h'
  · rw [ramp_eq_self (by linarith), Lasagna.TubeNeck.profile_eq_abs (by norm_num),
      abs_of_nonneg (by linarith), discDrop, smoothAbs_eq (by nlinarith [sq_abs v])]
    ring_nf
  · rw [discDrop_eq_zero h', Lasagna.TubeNeck.profile_of_abs_le (by norm_num)]
    · ring
    · rw [abs_of_nonneg (ramp_nonneg le_rfl _)]
      rcases le_total 0 (1 - |v|) with h1 | h1
      · exact (ramp_le h1).trans (by linarith)
      · rw [ramp_eq_zero (by linarith)]
        norm_num

/-- Between the discs there are no circles. -/
theorem profile_pinchTime_neg {v : ℝ} (h : |v| < 3 / 10) : profile (1 / 5) (pinchTime v) < 0 := by
  rcases le_or_gt (1 / 5) |v| with h' | h'
  · rw [profile_pinchTime h']
    linarith [one_lt_discDrop h]
  · by_contra hn
    have h1 := Lasagna.TubeNeck.abs_le_of_profile_nonneg (by norm_num) (not_lt.1 hn)
    have h2 := (cutAbs_mem v).2
    rw [pinchTime, ramp_eq_self (by linarith), abs_of_nonneg (by linarith)] at h1
    linarith

/-- The circles beyond the tips. -/
theorem profile_pinchTime_nonneg {v : ℝ} (h : 3 / 10 ≤ |v|) :
    0 ≤ profile (1 / 5) (pinchTime v) := by
  rw [← Lasagna.TubeNeck.profile_end (l := 1 / 5) (x := 7 / 10) (by norm_num) (by norm_num)]
  refine Lasagna.TubeNeck.profile_le_profile (by norm_num) ?_
  rw [abs_of_nonneg (pinchTime_mem v).1, pinchTime, cutAbs_eq_abs (by linarith)]
  rcases le_total 0 (1 - |v|) with h1 | h1
  · exact (ramp_le h1).trans (by norm_num; linarith)
  · rw [ramp_eq_zero (by linarith)]
    norm_num

/-- The circles shrink to the tips. -/
theorem profile_pinchTime_tip {v : ℝ} (h : |v| = 3 / 10) : profile (1 / 5) (pinchTime v) = 0 := by
  rw [pinchTime, cutAbs_eq_abs (by linarith), ramp_eq_self (by linarith), h]
  exact Lasagna.TubeNeck.profile_end (by norm_num) (by norm_num)

/-- **A move may be run along the pinch time** at the heights `4 t - 2` over the radii `t`. -/
theorem isTimeProfile_pinchTime :
    Lasagna.Saddle.IsTimeProfile (1 / 8) 0 fun t => pinchTime (4 * t - 2) where
  contDiff := contDiff_pinchTime.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  mem_Icc _ := pinchTime_mem _
  flat t h := by
    have hd : HasDerivAt (fun t => pinchTime (4 * t - 2))
        (deriv pinchTime (4 * t - 2) * (4 * 1)) t :=
      (contDiff_pinchTime.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul 4).sub_const 2)
    rw [hd.deriv] at h
    exact pinchTime_flat (by linarith)
  rest := ⟨1 / 4, 3 / 4, by norm_num, by norm_num,
    fun t h => pinchTime_eq_zero (le_abs.2 (.inr (by linarith))),
    fun t h => pinchTime_eq_zero (le_abs.2 (.inl (by linarith)))⟩

end StatementNotions

end
