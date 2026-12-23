/-
The depth in the tube of the handle, as a function of the height.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Level
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The depth of the handle

The points of the handle at the height `t` lie on the surface `spread = 1 / 4 - depth t` in the
tube.

## Main definition

* `FurtherProofs.InstantonKnot.Handle.depth`

## Main results

* `FurtherProofs.InstantonKnot.Handle.level_eq_zero`: points on these surfaces are zeros.
* `FurtherProofs.InstantonKnot.Handle.spread_eq`: the zeros above the plane.
-/

open Set Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

/-- The depth in the tube of the points of the handle at the height `t`. -/
def depth (t : ℝ) : ℝ := if t ≤ 0 then 0 else (8 - Real.log (ramp t))⁻¹

variable {t t' : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin 3)}

theorem depth_of_nonpos (h : t ≤ 0) : depth t = 0 := if_pos h

theorem depth_of_pos (h : 0 < t) : depth t = (8 - Real.log (ramp t))⁻¹ := if_neg h.not_ge

private theorem log_ramp_nonpos (h : 0 < t) : Real.log (ramp t) ≤ 0 :=
  Real.log_nonpos (ramp_pos h).le (ramp_le_one t)

theorem depth_nonneg (t : ℝ) : 0 ≤ depth t := by
  rcases le_or_gt t 0 with h | h
  · exact (depth_of_nonpos h).ge
  · rw [depth_of_pos h]
    exact inv_nonneg.2 (by linarith [log_ramp_nonpos h])

theorem depth_le (t : ℝ) : depth t ≤ 1 / 8 := by
  rcases le_or_gt t 0 with h | h
  · rw [depth_of_nonpos h]
    norm_num
  · rw [depth_of_pos h, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [log_ramp_nonpos h])

theorem monotone_ramp : Monotone ramp := fun t t' h => by
  rcases le_total (1 / 2) t' with h' | h'
  · exact (ramp_of_half_le h').symm ▸ ramp_le_one t
  · have h1 := Real.smoothTransition.monotone (show 4 * t - 1 ≤ 4 * t' - 1 by linarith)
    have h2 := Real.smoothTransition.le_one (4 * t' - 1)
    unfold ramp
    nlinarith

theorem monotone_depth : Monotone depth := fun t t' h => by
  rcases le_or_gt t 0 with h' | h'
  · exact (depth_of_nonpos h').trans_le (depth_nonneg t')
  · rw [depth_of_pos h', depth_of_pos (h'.trans_le h)]
    exact inv_anti₀ (by linarith [log_ramp_nonpos (h'.trans_le h)])
      (by linarith [Real.log_le_log (ramp_pos h') (monotone_ramp h)])

theorem continuous_depth : Continuous depth := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact continuousAt_const.congr ((eventually_lt_nhds h).mono fun s hs =>
      (depth_of_nonpos hs.le).symm)
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨continuousWithinAt_const.congr (fun s hs => depth_of_nonpos hs)
      (depth_of_nonpos le_rfl), continuousWithinAt_Ioi_iff_Ici.1 ?_⟩
    have h1 : Tendsto ramp (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs => ramp_pos hs⟩
      have h2 := contDiff_ramp.continuous.tendsto 0
      rw [ramp_eq_zero_iff.2 rfl] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => 8 - Real.log (ramp s)) (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_left _ 8 (tendsto_neg_atBot_atTop.comp
        (Real.tendsto_log_nhdsGT_zero.comp h1))
    rw [ContinuousWithinAt, depth_of_nonpos le_rfl]
    exact (tendsto_inv_atTop_zero.comp h2).congr' (eventually_mem_nhdsWithin.mono fun s hs =>
      (depth_of_pos hs).symm)
  · refine ContinuousAt.congr (f := fun s => (8 - Real.log (ramp s))⁻¹) ?_
      ((eventually_gt_nhds h).mono fun s hs => (depth_of_pos hs).symm)
    exact (continuousAt_const.sub (contDiff_ramp.continuous.continuousAt.log (ramp_pos h).ne')).inv₀
      (show 0 < 8 - Real.log (ramp t) by linarith [log_ramp_nonpos h]).ne'

/-- Points of the plane outside the tube are zeros. -/
theorem level_eq_zero_of_le (h : p.1 = 0) (h' : 1 / 4 ≤ spread p) : level p = 0 := by
  rw [level, bump_eq_zero_iff.2 h', ramp_eq_zero_iff.2 h, sub_zero]

/-- **Points at the depth of their height** are zeros. -/
theorem level_eq_zero (h : 0 ≤ p.1) (h' : spread p = 1 / 4 - depth p.1) : level p = 0 := by
  rw [level, bump, h', sub_sub_cancel]
  rcases h.eq_or_lt with h0 | h0
  · rw [← h0, ramp_eq_zero_iff.2 rfl, depth_of_nonpos le_rfl, expNegInvGlue.zero, mul_zero,
      sub_zero]
  · have h1 : 0 < 8 - Real.log (ramp p.1) := by linarith [log_ramp_nonpos h0]
    rw [depth_of_pos h0, expNegInvGlue, if_neg (inv_pos.2 h1).not_ge, inv_inv, ← Real.exp_add,
      neg_sub, add_sub_cancel, Real.exp_log (ramp_pos h0), sub_self]

/-- **The zeros above the plane** are at the depth of their height. -/
theorem spread_eq (h : level p = 0) (h0 : 0 < p.1) : spread p = 1 / 4 - depth p.1 := by
  have h1 : ramp p.1 = bump p := sub_eq_zero.1 h
  have h2 : 0 < 1 / 4 - spread p := by
    by_contra h2
    have h3 := bump_eq_zero_iff.2 (sub_nonpos.1 (not_lt.1 h2))
    exact (ramp_pos h0).ne' (h1.trans h3)
  rw [bump, expNegInvGlue, if_neg h2.not_ge, ← Real.exp_add] at h1
  rw [depth_of_pos h0, h1, Real.log_exp, sub_add_cancel_left, neg_neg, inv_inv, sub_sub_cancel]

end FurtherProofs.InstantonKnot.Handle
