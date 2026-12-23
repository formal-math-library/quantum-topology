/-
The profile of the neck of the fold model and a profile of two caps.
-/
import Canon.Lemmas.Lasagna.TwoHandle.FoldProfile
import Canon.Lemmas.Lasagna.TwoHandle.Twist.TubeSheet

/-!
# The two profiles

The tube profile is a quarter of the squared radius of the fold model and is positive.  The cap
profile equals it outside the waist, is negative at `0` and increases away from `0`, so each
value from `0` on is taken transversally.

## Main results

* `Lasagna.TwistModel.tubeProfile`, `Lasagna.TwistModel.capProfile` with their properties.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

/-- The profile of the tube. -/
def tubeProfile (X : ℝ) : ℝ := FoldProfile.radius X ^ 2 / 4

/-- The weight of the waist in the cap profile. -/
def waistWeight (X : ℝ) : ℝ := fall ((29 / 50) ^ 2) (112 / 2500) (X ^ 2)

/-- The profile of two caps. -/
def capProfile (X : ℝ) : ℝ :=
  ((2 * |X| - 1) ^ 2 - waistWeight X * (58 / 25 - 4 * |X|)) / 4

theorem isNeckProfile_tubeProfile : IsNeckProfile tubeProfile where
  contDiff := (FoldProfile.contDiff_radius.pow 2).div_const 4
  straight X h := by rw [tubeProfile, FoldProfile.radius_straight h]
  lt_one X h := by
    have h1 := FoldProfile.radius_le (x := X) (by linarith)
    have h2 := FoldProfile.radius_pos X
    unfold tubeProfile
    nlinarith

theorem tubeProfile_pos (X : ℝ) : 0 < tubeProfile X := by
  have := FoldProfile.radius_pos X
  unfold tubeProfile
  positivity

theorem waistWeight_mem_Icc (X : ℝ) : waistWeight X ∈ Icc (0 : ℝ) 1 := fall_mem_Icc

theorem waistWeight_of_le {X : ℝ} (h : |X| ≤ 27 / 50) : waistWeight X = 1 :=
  fall_eq_one (by norm_num) (by rw [← sq_abs]; nlinarith [abs_nonneg X])

theorem waistWeight_of_ge {X : ℝ} (h : 29 / 50 ≤ |X|) : waistWeight X = 0 :=
  fall_eq_zero (by norm_num) (by rw [← sq_abs X]; gcongr)

theorem capProfile_zero : capProfile 0 = -33 / 100 := by
  rw [capProfile, waistWeight_of_le (by norm_num)]
  norm_num

theorem isNeckProfile_capProfile : IsNeckProfile capProfile where
  contDiff := by
    refine contDiff_iff_contDiffAt.2 fun X => ?_
    rcases eq_or_ne X 0 with rfl | hX
    · refine ((contDiffAt_id.pow 2).sub (contDiffAt_const (c := 33 / 100))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 27 / 50 by norm_num)]
        with y hy
      rw [capProfile, waistWeight_of_le (by simpa [Real.dist_eq] using hy)]
      simp only [id_eq, ← sq_abs y]
      ring
    · have ha : ContDiffAt ℝ ∞ (fun y : ℝ => |y|) X := contDiffAt_norm ℝ hX
      exact ((((contDiffAt_const.mul ha).sub contDiffAt_const).pow 2).sub
        ((contDiff_fall.comp (contDiff_id.pow 2)).contDiffAt.mul
          (contDiffAt_const.sub (contDiffAt_const.mul ha)))).div_const 4
  straight X h := by rw [capProfile, waistWeight_of_ge h, zero_mul, sub_zero]
  lt_one X h := by
    obtain ⟨a, -⟩ := waistWeight_mem_Icc X
    have := mul_nonneg a (show 0 ≤ 58 / 25 - 4 * |X| by linarith)
    have := abs_nonneg X
    unfold capProfile
    nlinarith

theorem capProfile_neg (X : ℝ) : capProfile (-X) = capProfile X := by
  simp [capProfile, waistWeight, abs_neg]

theorem deriv_capProfile_pos {X : ℝ} (hX : 0 < X) : 0 < deriv capProfile X := by
  have he : capProfile =ᶠ[𝓝 X]
      fun y => ((2 * y - 1) ^ 2 - waistWeight y * (58 / 25 - 4 * y)) / 4 :=
    eventually_of_mem (Ioi_mem_nhds hX) fun y hy => by
      simp [capProfile, abs_of_pos (show (0 : ℝ) < y from hy)]
  have hw : HasDerivAt waistWeight
      (deriv (fall ((29 / 50) ^ 2) (112 / 2500)) (X ^ 2) * (2 * X)) X :=
    (((contDiff_fall.differentiable (by simp) (X ^ 2)).hasDerivAt).comp X
      (hasDerivAt_pow 2 X)).congr_deriv (by norm_num)
  have hd := (((((hasDerivAt_id X).const_mul 2).sub_const 1).pow 2).sub
    (hw.mul (((hasDerivAt_id X).const_mul 4).const_sub (58 / 25)))).div_const 4
  rw [he.deriv_eq, show deriv (fun y => ((2 * y - 1) ^ 2 - waistWeight y * (58 / 25 - 4 * y)) / 4) X
    = _ from hd.deriv]
  obtain ⟨a, -⟩ := waistWeight_mem_Icc X
  simp only [id_eq, mul_one]
  norm_num
  rcases lt_or_ge X (27 / 50) with h | h
  · have hflat : deriv (fall ((29 / 50) ^ 2) (112 / 2500)) (X ^ 2) = 0 := by
      have e : fall ((29 / 50) ^ 2) (112 / 2500) =ᶠ[𝓝 (X ^ 2)] fun _ => 1 :=
        eventually_of_mem (Iio_mem_nhds (show X ^ 2 < (27 / 50) ^ 2 by gcongr))
          fun v hv => fall_eq_one (by norm_num) (by linarith [show v < (27 / 50 : ℝ) ^ 2 from hv])
      rw [e.deriv_eq, deriv_const]
    norm_num at hflat
    rw [hflat, waistWeight_of_le (by rw [abs_of_pos hX]; exact h.le)]
    linarith
  · have hf := deriv_fall_nonpos (b := (29 / 50) ^ 2) (w := 112 / 2500) (u := X ^ 2) (by norm_num)
    norm_num at hf
    rcases le_or_gt X (29 / 50) with h' | h'
    · nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hf) hX.le)
        (show 0 ≤ 58 / 25 - 4 * X by linarith)]
    · have hflat : deriv (fall ((29 / 50) ^ 2) (112 / 2500)) (X ^ 2) = 0 := by
        have e : fall ((29 / 50) ^ 2) (112 / 2500) =ᶠ[𝓝 (X ^ 2)] fun _ => 0 :=
          eventually_of_mem (Ioi_mem_nhds (show (29 / 50) ^ 2 < X ^ 2 by gcongr))
            fun v hv => fall_eq_zero (by norm_num) (le_of_lt hv)
        rw [e.deriv_eq, deriv_const]
      norm_num at hflat
      rw [hflat, waistWeight_of_ge (by rw [abs_of_pos hX]; exact h'.le)]
      linarith

/-- Each value from `0` on is taken transversally. -/
theorem deriv_capProfile_ne_zero {X : ℝ} (h : 0 ≤ capProfile X) : deriv capProfile X ≠ 0 := by
  rcases lt_trichotomy X 0 with hX | hX | hX
  · have e : capProfile = fun y => capProfile (-y) := funext fun y => (capProfile_neg y).symm
    rw [e, deriv_comp_neg]
    exact (neg_lt_zero.2 (deriv_capProfile_pos (neg_pos.2 hX))).ne
  · subst hX
    rw [capProfile_zero] at h
    norm_num at h
  · exact (deriv_capProfile_pos hX).ne'

end Lasagna.TwistModel

end
