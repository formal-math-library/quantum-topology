/-
A map of an annulus onto a collar of a band with a flap.
-/
import Canon.Lemmas.Skein.SameBands.LiftedCurves
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# An annulus that follows a band and has a flap

The annulus `1 ≤ |z| ≤ 7` is mapped to the strip of parameters `(s, t)` of a band, where `s` is
read modulo `1`: the ring `1 ≤ |z| ≤ 2` goes to the band `|t| ≤ 1`, the horizontal strip
`|im z + 4| ≤ 1 / 2` goes to a piece of `7 / 2 ≤ t ≤ 9 / 2` with small `|s|`, and everything else
has `t < 5 / 3` or small `|s|`.

## Main definitions

* `FurtherNotions.KirbySlide.turn δ z`, `FurtherNotions.KirbySlide.height z`: the two parameters.
* `FurtherNotions.KirbySlide.flapLift δ z₀ z`: the pair of them, the first one followed continuously
  from the point `z₀`.

## Main results

* `FurtherNotions.KirbySlide.height_lt_height`: the second parameter increases along the rays.
* `FurtherNotions.KirbySlide.injective_fderiv_flapLift`: the two parameters are local coordinates.
* `FurtherNotions.KirbySlide.eq_of_turn_of_height`: the two parameters determine the point.
-/

open Set Function Real
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

/-! ### The height -/

/-- The height on the circle of radius `r`, away from the strip: it increases from `-1` to `1` for
`1 ≤ r ≤ 2` and stays below `5 / 3`. -/
def profile (r : ℝ) : ℝ :=
  (5 - 8 / r ^ 2) / 3

/-- The profile of the unit circle is `-1`. -/
theorem profile_one : profile 1 = -1 := by
  norm_num [profile]

/-- The profile of the circle of radius `2` is `1`. -/
theorem profile_two : profile 2 = 1 := by
  norm_num [profile]

/-- The profile stays below `5 / 3`. -/
theorem profile_lt {r : ℝ} (hr : 0 < r) : profile r < 5 / 3 := by
  have : 0 < 8 / r ^ 2 := by positivity
  rw [profile]
  linarith

/-- The profile is strictly increasing on the positive radii. -/
theorem profile_lt_profile {r r' : ℝ} (hr : 0 < r) (h : r < r') : profile r < profile r' := by
  have : 8 / r' ^ 2 < 8 / r ^ 2 := by gcongr
  rw [profile, profile]
  linarith

/-- The profile is smooth away from `0`. -/
theorem contDiffAt_profile {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ profile r := by
  have h : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  unfold profile
  fun_prop (disch := assumption)

/-- The profile has a positive derivative at every positive radius. -/
theorem exists_hasDerivAt_profile {r : ℝ} (hr : 0 < r) : ∃ d, 0 < d ∧ HasDerivAt profile d r := by
  have h1 := ((((hasDerivAt_pow 2 r).fun_inv (pow_ne_zero 2 hr.ne')).const_mul 8).const_sub
    5).div_const 3
  refine ⟨8 * (2 * r / (r ^ 2) ^ 2) / 3, by positivity, h1.congr_deriv ?_⟩
  norm_num
  ring

/-- The second parameter of the point `z`: near the strip it is `-im z`. -/
def height (z : ℂ) : ℝ :=
  profile ‖z‖ + smoothTransition (2 * -z.im - 5) * (-z.im - profile ‖z‖)

/-- Above the level `-5 / 2` the height is the profile of the absolute value. -/
theorem height_of_neg_im_le {z : ℂ} (h : -z.im ≤ 5 / 2) : height z = profile ‖z‖ := by
  rw [height, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- Below the level `-3` the height is `-im z`. -/
theorem height_of_three_le {z : ℂ} (h : 3 ≤ -z.im) : height z = -z.im := by
  rw [height, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The depth of a point below the real axis is at most its absolute value. -/
theorem neg_im_le_norm (z : ℂ) : -z.im ≤ ‖z‖ :=
  (neg_le_abs _).trans (Complex.abs_im_le_norm z)

/-- Below the level `-5 / 2` the height lies between the profile and `-im z`. -/
theorem height_mem_Icc {z : ℂ} (h : 5 / 2 < -z.im) : height z ∈ Icc (profile ‖z‖) (-z.im) := by
  have h0 : 0 < ‖z‖ := by linarith [neg_im_le_norm z]
  have h1 := profile_lt h0
  have h2 := smoothTransition.nonneg (2 * -z.im - 5)
  have h3 := smoothTransition.le_one (2 * -z.im - 5)
  rw [height]
  constructor <;> nlinarith

/-- The height increases along the rays. -/
theorem height_lt_height {z : ℂ} (hz : z ≠ 0) {r r' : ℝ} (hr : 0 < r) (h : r < r') :
    height (r • z) < height (r' • z) := by
  have hz' := norm_pos_iff.2 hz
  have e : ∀ ρ : ℝ, 0 < ρ → height (ρ • z) = profile (ρ * ‖z‖) +
      smoothTransition (2 * (ρ * -z.im) - 5) * (ρ * -z.im - profile (ρ * ‖z‖)) := fun ρ hρ => by
    rw [height, norm_smul, norm_of_nonneg hρ.le]
    simp
  have hr' := hr.trans h
  rw [e r hr, e r' hr']
  have h1 : profile (r * ‖z‖) < profile (r' * ‖z‖) :=
    profile_lt_profile (by positivity) (by gcongr)
  have h2 := profile_lt (r := r' * ‖z‖) (by positivity)
  have h3 := smoothTransition.nonneg (2 * (r * -z.im) - 5)
  have h4 := smoothTransition.le_one (2 * (r * -z.im) - 5)
  obtain hy | hy := le_or_gt (r' * -z.im) (5 / 2)
  · have hy' : r * -z.im ≤ 5 / 2 := by
      obtain h5 | h5 := le_or_gt 0 (-z.im)
      · exact (mul_le_mul_of_nonneg_right h.le h5).trans hy
      · nlinarith
    rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  · have hz0 : 0 < -z.im := by
      by_contra h5
      nlinarith
    have h5 : r * -z.im < r' * -z.im := by gcongr
    have h6 : smoothTransition (2 * (r * -z.im) - 5) ≤ smoothTransition (2 * (r' * -z.im) - 5) :=
      smoothTransition.monotone (by linarith)
    obtain h7 | h7 := h4.lt_or_eq
    · nlinarith [mul_nonneg (sub_nonneg.2 h6) (show 0 ≤ r' * -z.im - profile (r' * ‖z‖) by
        linarith), mul_pos (sub_pos.2 h7) (sub_pos.2 h1), mul_nonneg h3 (sub_nonneg.2 h5.le)]
    · have h8 : smoothTransition (2 * (r' * -z.im) - 5) = 1 :=
        (smoothTransition.le_one _).antisymm (h7.ge.trans h6)
      rw [h7, h8]
      linarith

/-- The height is smooth away from the origin. -/
theorem contDiffAt_height {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ height z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => profile ‖z‖) z :=
    (contDiffAt_profile (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => -z.im) z := Complex.imCLM.contDiff.neg.contDiffAt
  exact h1.add ((smoothTransition.contDiffAt.comp z
    ((contDiffAt_const.mul h2).sub contDiffAt_const)).mul (h2.sub h1))

/-- The derivative of the height along a ray is positive. -/
theorem exists_hasDerivAt_height {z : ℂ} (hz : z ≠ 0) :
    ∃ d, 0 < d ∧ HasDerivAt (fun r : ℝ => height (r • z)) d 1 := by
  have hz' := norm_pos_iff.2 hz
  obtain ⟨d, hd, h1⟩ := exists_hasDerivAt_profile hz'
  have h2 : HasDerivAt (fun r : ℝ => profile (r * ‖z‖)) (d * ‖z‖) 1 := by
    have h3 : HasDerivAt (fun r : ℝ => r * ‖z‖) ‖z‖ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖z‖
    exact HasDerivAt.comp (h₂ := profile) (1 : ℝ) (by simpa using h1) h3
  have h3 : HasDerivAt (fun r : ℝ => r * -z.im) (-z.im) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (-z.im)
  have h4 : HasDerivAt (fun r : ℝ => smoothTransition (2 * (r * -z.im) - 5))
      (deriv smoothTransition (2 * -z.im - 5) * (2 * -z.im)) 1 := by
    have h5 : HasDerivAt smoothTransition (deriv smoothTransition (2 * -z.im - 5))
        (2 * (1 * -z.im) - 5) := by
      rw [one_mul]
      exact (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasDerivAt
    exact HasDerivAt.comp (h₂ := smoothTransition) (1 : ℝ) h5 ((h3.const_mul 2).sub_const 5)
  have h5 := h2.add (h4.mul (h3.sub h2))
  refine ⟨_, ?_, h5.congr_of_eventuallyEq ?_⟩
  · have h6 := smoothTransition.monotone.deriv_nonneg (x := 2 * -z.im - 5)
    have h7 := smoothTransition.nonneg (2 * -z.im - 5)
    have h8 := smoothTransition.le_one (2 * -z.im - 5)
    have h9 := profile_lt hz'
    have h10 := mul_pos hd hz'
    simp only [one_mul, Pi.sub_apply]
    obtain hy | hy := le_or_gt (-z.im) (5 / 2)
    · have e : deriv smoothTransition (2 * -z.im - 5) = 0 := by
        refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
        rw [smoothTransition.zero_of_nonpos (by linarith)]
        exact smoothTransition.nonneg x
      rw [e, smoothTransition.zero_of_nonpos (by linarith)]
      linarith
    · have h11 := mul_nonneg (mul_nonneg h6 (show 0 ≤ 2 * -z.im by linarith))
        (show 0 ≤ -z.im - profile ‖z‖ by linarith)
      obtain h12 | h12 := h8.lt_or_eq
      · nlinarith [mul_nonneg h7 (show 0 ≤ -z.im by linarith), mul_pos (sub_pos.2 h12) h10]
      · rw [h12]
        linarith
  · filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with r hr
    rw [height, norm_smul, norm_of_nonneg hr.le]
    simp

/-! ### The turn -/

variable {δ : ℝ}

/-- The first parameter of the point `z`: the lower half-plane is the part `|s| < δ / 2`. -/
def turn (δ : ℝ) (z : ℂ) : ℝ :=
  δ / 2 + Skein.lateParam δ (Complex.arg z / (2 * π))

/-- The two parameters of the point `z`, the first one followed from the point `z₀`. -/
def flapLift (δ : ℝ) (z₀ z : ℂ) : ℝ × ℝ :=
  (δ / 2 + Skein.lateParam δ (((Complex.log (z / z₀)).im + Complex.arg z₀) / (2 * π)), height z)

/-- The reparametrisation of the line commutes with integral translations. -/
theorem lateParam_add_int (δ t : ℝ) (k : ℤ) :
    Skein.lateParam δ (t + k) = Skein.lateParam δ t + k := by
  simpa using Skein.apply_add_int_of_add_one (Skein.lateParam_add_one δ) k t

/-- Followed from another point the first parameter changes by an integer. -/
theorem exists_int_flapLift (δ : ℝ) {z₀ z : ℂ} (hz₀ : z₀ ≠ 0) (hz : z ≠ 0) :
    ∃ k : ℤ, flapLift δ z₀ z = (turn δ z + k, height z) := by
  have h := Complex.arg_mul_coe_angle (div_ne_zero hz hz₀) hz₀
  rw [div_mul_cancel₀ _ hz₀, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, Prod.ext ?_ rfl⟩
  have e : ((Complex.log (z / z₀)).im + Complex.arg z₀) / (2 * π) =
      Complex.arg z / (2 * π) + ((-k : ℤ) : ℝ) := by
    rw [Complex.log_im, div_add' _ _ _ (by positivity)]
    push_cast
    congr 1
    linarith
  show δ / 2 + Skein.lateParam δ _ = _
  rw [e, lateParam_add_int, turn, add_assoc]

/-- At the point from which the parameters are followed, they are the turn and the height. -/
theorem flapLift_self (δ : ℝ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    flapLift δ z₀ z₀ = (turn δ z₀, height z₀) := by
  simp [flapLift, turn, div_self hz₀]

/-- The two parameters, followed from a point, are smooth at this point. -/
theorem contDiffAt_flapLift (δ : ℝ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (flapLift δ z₀) z₀ := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (z / z₀)) z₀ := by
    have h2 : ContDiffAt ℝ ∞ Complex.log (z₀ / z₀) := by
      rw [div_self hz₀]
      exact (Complex.contDiffAt_log (by simp)).restrict_scalars ℝ
    exact ContDiffAt.comp (g := Complex.log) (f := fun z : ℂ => z / z₀) z₀ h2
      (contDiffAt_id.div_const z₀)
  have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (z / z₀)).im) z₀ :=
    Complex.imCLM.contDiff.contDiffAt.comp z₀ h1
  refine ContDiffAt.prodMk (contDiffAt_const.add ?_) (contDiffAt_height hz₀)
  exact (Skein.contDiff_lateParam δ).contDiffAt.comp z₀ ((h3.add contDiffAt_const).div_const _)

/-- The two parameters are local coordinates. -/
theorem injective_fderiv_flapLift (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    Injective (fderiv ℝ (flapLift δ z₀) z₀) := by
  have h : HasFDerivAt (flapLift δ z₀) (fderiv ℝ (flapLift δ z₀) z₀) z₀ :=
    ((contDiffAt_flapLift δ hz₀).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ w : ℂ, HasDerivAt (fun r : ℝ => flapLift δ z₀ (z₀ * (1 + r * w)))
      (fderiv ℝ (flapLift δ z₀) z₀ (z₀ * w)) 0 := fun w => by
    have h2 : HasDerivAt (fun r : ℝ => z₀ * (1 + r * w)) (z₀ * w) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w |>.const_add 1
        |>.const_mul z₀)
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h h2 (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨w, rfl⟩ : ∃ w, z₀ * w = v := ⟨v / z₀, mul_div_cancel₀ v hz₀⟩
  have hw : w.im = 0 := by
    have h2 : HasDerivAt (fun r : ℝ => (Complex.log (1 + r * w)).im) w.im 0 := by
      have h3 : HasDerivAt (fun r : ℝ => 1 + (r : ℂ) * w) w 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w).const_add 1
      have h4 := h3.clog_real (by simp)
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4).congr_deriv (by simp)
    have h5 := (Skein.hasDerivAt_lateParam δ (((Complex.log (1 + (0 : ℝ) * w)).im +
      Complex.arg z₀) / (2 * π))).differentiableAt.hasDerivAt
    have h6 := (HasDerivAt.comp (0 : ℝ) h5 ((h2.add_const (Complex.arg z₀)).div_const
      (2 * π))).const_add (δ / 2)
    have h7 := (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) (key w)).unique (h6.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => by
        simp [flapLift, mul_div_cancel_left₀ _ hz₀]))
    rw [hv] at h7
    have h8 := Skein.deriv_lateParam_pos h0 h1 (((Complex.log (1 + (0 : ℝ) * w)).im +
      Complex.arg z₀) / (2 * π))
    have h9 : deriv (Skein.lateParam δ) (((Complex.log (1 + (0 : ℝ) * w)).im +
      Complex.arg z₀) / (2 * π)) * (w.im / (2 * π)) = 0 := by
      simpa using h7.symm
    exact (div_eq_zero_iff.1 ((mul_eq_zero.1 h9).resolve_left h8.ne')).resolve_right
      (by positivity)
  obtain ⟨d, hd, h2⟩ := exists_hasDerivAt_height hz₀
  have h3 : HasDerivAt (fun r : ℝ => 1 + r * w.re) w.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.re).const_add 1
  have h4 := HasDerivAt.comp_of_eq (0 : ℝ) h2 h3 (by simp)
  have h5 := (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) (key w)).unique
    (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
      have e : z₀ * (1 + r * w) = (1 + r * w.re : ℝ) • z₀ := by
        rw [Complex.real_smul, mul_comm]
        congr 1
        apply Complex.ext <;> simp [hw]
      simp only [comp_apply, flapLift, e]))
  rw [hv] at h5
  have h6 : w.re = 0 := by simpa [hd.ne'] using h5.symm
  rw [show w = 0 from Complex.ext h6 hw, mul_zero]

/-! ### Position of the parameters -/

/-- On the half period before `0` the reparametrisation of the line is linear with slope `2 δ`. -/
theorem lateParam_of_mem_Icc (δ : ℝ) {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) 0) :
    Skein.lateParam δ x = 2 * δ * x := by
  have h : ∫ y in (0 : ℝ)..x, Skein.lateBump y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_ge hx.2] at hy
    exact smoothTransition.zero_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [pi_pos, hy.2]) (by nlinarith [pi_pos, hy.1, hx.1]))
  rw [Skein.lateParam, h, zero_div, mul_zero, add_zero]

/-- In the lower half-plane the turn is an affine function of the argument. -/
theorem turn_of_im_neg (δ : ℝ) {z : ℂ} (hz : z.im < 0) :
    turn δ z = δ / 2 + δ * Complex.arg z / π := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_neg_iff.2 hz
  rw [turn, lateParam_of_mem_Icc]
  · field_simp
  · constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · exact div_nonpos_of_nonpos_of_nonneg h2.le (by positivity)

/-- In the lower half-plane the first parameter is small. -/
theorem abs_turn_lt (h0 : 0 < δ) {z : ℂ} (hz : z.im < 0) : |turn δ z| < δ / 2 := by
  have h1 : -1 < Complex.arg z / π := by
    rw [lt_div_iff₀ pi_pos]
    linarith [Complex.neg_pi_lt_arg z]
  have h2 : Complex.arg z / π < 0 := div_neg_of_neg_of_pos (Complex.arg_neg_iff.2 hz) pi_pos
  rw [turn_of_im_neg δ hz, mul_div_assoc, abs_lt]
  constructor <;> nlinarith

/-- Points with the same parameters, the first one read modulo `1`, are equal. -/
theorem eq_of_turn_of_height (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    {k : ℤ} (h : turn δ w = turn δ z + k) (h' : height z = height w) : z = w := by
  have h2 : Complex.arg w / (2 * π) = Complex.arg z / (2 * π) + k := by
    refine (Skein.strictMono_lateParam h0 h1).injective ?_
    rw [lateParam_add_int]
    rw [turn, turn] at h
    linarith
  have h3 : ∀ u : ℂ, -(1 / 2) < Complex.arg u / (2 * π) ∧ Complex.arg u / (2 * π) ≤ 1 / 2 :=
    fun u => ⟨by
      rw [lt_div_iff₀ (by positivity)]
      linarith [Complex.neg_pi_lt_arg u], by
      rw [div_le_iff₀ (by positivity)]
      linarith [Complex.arg_le_pi u]⟩
  have h4 : k = 0 := by
    have h5 : (k : ℝ) < 1 := by linarith [(h3 z).1, (h3 w).2]
    have h6 : (-1 : ℝ) < k := by linarith [(h3 z).2, (h3 w).1]
    have h7 : k < 1 := by exact_mod_cast h5
    have h8 : -1 < k := by exact_mod_cast h6
    omega
  have h5 : Complex.arg z = Complex.arg w := by
    rw [h4, Int.cast_zero, add_zero] at h2
    exact ((div_left_inj' (by positivity)).1 h2).symm
  have h6 := (Complex.arg_eq_arg_iff hz hw).1 h5
  have h7 : w = (‖w‖ / ‖z‖) • z := by
    rw [Complex.real_smul]
    push_cast
    exact h6.symm
  have h8 : 0 < ‖w‖ / ‖z‖ := div_pos (norm_pos_iff.2 hw) (norm_pos_iff.2 hz)
  obtain h9 | h9 | h9 := lt_trichotomy (‖w‖ / ‖z‖) 1
  · have := height_lt_height hz h8 h9
    rw [← h7, one_smul, h'] at this
    exact absurd this (lt_irrefl _)
  · rw [h7, h9, one_smul]
  · have := height_lt_height hz one_pos h9
    rw [← h7, one_smul, h'] at this
    exact absurd this (lt_irrefl _)

end FurtherNotions.KirbySlide

end
