/-
The angles of the lanes during a half turn of the disc.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Lasagna.TwoHandle.Twist.TripleSheet

/-!
# The angles at the lanes during a half turn

The disc is turned by the angle `π c`, for `c` from `0` to `1`, so the lanes at `-1`, `0`, `1` move
to `1`, `0`, `-1`.  The vector which is `I` in the coordinates has a continuous argument on the
disc, so the angles at the three lanes move continuously, and their total changes are fixed up to
one integer: the middle angle loses half a turn beyond the turn, and the two outer ones exchange.

## Main definitions and results

* `Lasagna.TwistModel.turnUnit c`: the unit of the angle `π c`.
* `Lasagna.TwistModel.halfTurnVec Φ y c`: the vector at the lane `y` in the turned disc.
* `Lasagna.TwistModel.exists_halfTurnAngles`: the angles of the three lanes.
-/

open scoped ContDiff Topology Real
open Set Function Metric

noncomputable section

namespace Lasagna.TwistModel

/-- The unit of the angle `π c`. -/
def turnUnit (c : ℝ) : ℂ := Complex.exp ((π * c : ℝ) * Complex.I)

theorem turnUnit_ne_zero (c : ℝ) : turnUnit c ≠ 0 := Complex.exp_ne_zero _

theorem norm_turnUnit (c : ℝ) : ‖turnUnit c‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem contDiff_turnUnit : ContDiff ℝ ∞ turnUnit :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

theorem turnUnit_zero : turnUnit 0 = 1 := by simp [turnUnit]

theorem turnUnit_one : turnUnit 1 = -1 := by simp [turnUnit]

/-- The vector at the lane `y` of the disc turned by `π c` which is `I` in the coordinates. -/
def halfTurnVec (Φ : ℂ → ℂ) (y c : ℝ) : ℂ :=
  (turnUnit c)⁻¹ * invFun (fderiv ℝ Φ (turnUnit c * y)) Complex.I

theorem halfTurnVec_zero (Φ : ℂ → ℂ) (y : ℝ) : halfTurnVec Φ y 0 = laneVec Φ y := by
  simp [halfTurnVec, turnUnit_zero, laneVec]

theorem halfTurnVec_one (Φ : ℂ → ℂ) (y : ℝ) : halfTurnVec Φ y 1 = -laneVec Φ (-y) := by
  simp [halfTurnVec, turnUnit_one, laneVec]

variable {Φ : ℂ → ℂ}

theorem fderiv_halfTurnVec (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) (y c : ℝ) :
    fderiv ℝ Φ (turnUnit c * y) (turnUnit c * halfTurnVec Φ y c) = Complex.I := by
  rw [halfTurnVec, mul_inv_cancel_left₀ (turnUnit_ne_zero c)]
  exact invFun_eq ((LinearMap.equivOfDetNeZero _ (hΦ _)).surjective Complex.I)

theorem halfTurnVec_ne_zero (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) (y c : ℝ) :
    halfTurnVec Φ y c ≠ 0 := fun h => by
  have h1 := fderiv_halfTurnVec hΦ y c
  rw [h, mul_zero, map_zero] at h1
  exact Complex.I_ne_zero h1.symm

/-- The inverse image of `I` moves smoothly. -/
theorem contDiff_invFun_fderiv (hΦs : ContDiff ℝ ∞ Φ) (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) :
    ContDiff ℝ ∞ fun z => invFun (fderiv ℝ Φ z) Complex.I := by
  have hbij : ∀ z, Bijective (fderiv ℝ Φ z) := fun z =>
    (LinearMap.equivOfDetNeZero _ (hΦ z)).bijective
  let e : ∀ z, ℂ ≃L[ℝ] ℂ := fun z =>
    (LinearEquiv.ofBijective (fderiv ℝ Φ z : ℂ →ₗ[ℝ] ℂ) (hbij z)).toContinuousLinearEquiv
  have he : ∀ z, (e z : ℂ →L[ℝ] ℂ) = fderiv ℝ Φ z := fun z => ContinuousLinearMap.ext fun _ => rfl
  have heq : (fun z => invFun (fderiv ℝ Φ z) Complex.I) =
      fun z => (fderiv ℝ Φ z).inverse Complex.I := funext fun z => (hbij z).1 (by
    rw [invFun_eq ((hbij z).2 Complex.I)]
    conv_rhs => rw [← he z, ContinuousLinearMap.inverse_equiv]
    exact ((e z).apply_symm_apply Complex.I).symm)
  rw [heq]
  exact contDiff_iff_contDiffAt.2 fun z =>
    ((he z ▸ contDiffAt_map_inverse (e z)).comp z
      ((hΦs.fderiv_right le_rfl).contDiffAt)).clm_apply contDiffAt_const

theorem contDiff_halfTurnVec (hΦs : ContDiff ℝ ∞ Φ) (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) (y : ℝ) :
    ContDiff ℝ ∞ (halfTurnVec Φ y) :=
  (contDiff_turnUnit.inv turnUnit_ne_zero).mul
    ((contDiff_invFun_fderiv hΦs hΦ).comp (contDiff_turnUnit.mul contDiff_const))

/-- The angle at a lane of slope `2` of a vector of argument `ψ`. -/
def outerAngle (ψ : ℝ) : ℝ :=
  π / 2 - ψ + Real.arctan (Real.sin ψ * Real.cos ψ / (1 + Real.cos ψ ^ 2))

theorem continuous_outerAngle : Continuous outerAngle :=
  (continuous_const.sub continuous_id).add (Real.continuous_arctan.comp
    ((Real.continuous_sin.mul Real.continuous_cos).div
      (continuous_const.add (Real.continuous_cos.pow 2)) fun ψ => by positivity))

theorem outerAngle_sub_pi (ψ : ℝ) : outerAngle (ψ - π) = outerAngle ψ + π := by
  simp only [outerAngle, Real.sin_sub_pi, Real.cos_sub_pi, neg_mul_neg, neg_sq]
  ring

theorem exists_eq_smul_outerAngle {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧
      (⟨2 * (r * Real.cos ψ), r * Real.sin ψ⟩ : ℂ) = κ • angleDir (outerAngle ψ) := by
  set s := Real.sin ψ
  set c := Real.cos ψ
  set t := s * c / (1 + c ^ 2) with ht
  have hc : 0 < 1 + c ^ 2 := by positivity
  have hq : 0 < √(1 + t ^ 2) := by positivity
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  refine ⟨r * (1 + c ^ 2) * √(1 + t ^ 2), by positivity, ?_⟩
  have e : outerAngle ψ = π / 2 - (ψ - Real.arctan t) := by
    rw [outerAngle]
    ring
  have h1 : Real.sin (outerAngle ψ) = (c * 1 + s * t) / √(1 + t ^ 2) := by
    rw [e, Real.sin_pi_div_two_sub, Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
    ring
  have h2 : Real.cos (outerAngle ψ) = (s * 1 - c * t) / √(1 + t ^ 2) := by
    rw [e, Real.cos_pi_div_two_sub, Real.sin_sub, Real.cos_arctan, Real.sin_arctan]
    ring
  apply Complex.ext
  · show 2 * (r * c) = _
    simp only [Complex.real_smul, Complex.re_ofReal_mul, angleDir, h1]
    field_simp
    rw [ht]
    field_simp
    linear_combination (-c) * hsc
  · show r * s = _
    simp only [Complex.real_smul, Complex.im_ofReal_mul, angleDir, h2]
    field_simp
    rw [ht]
    field_simp
    ring

theorem exists_eq_smul_middleAngle {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧
      (⟨-1 * (r * Real.cos ψ), r * Real.sin ψ⟩ : ℂ) = κ • angleDir (ψ - π / 2) := by
  refine ⟨r, hr, Complex.ext ?_ ?_⟩ <;>
    simp [angleDir, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]

/-- The code of a vector determines its angle up to whole turns. -/
theorem exists_eq_add_of_smul_angleDir {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a • angleDir α = b • angleDir β) : ∃ n : ℤ, α = β + 2 * π * n := by
  have h1 : a * Real.sin α = b * Real.sin β := by
    simpa [angleDir] using congrArg Complex.re h
  have h2 : a * Real.cos α = b * Real.cos β := by
    simpa [angleDir] using congrArg Complex.im h
  have hab : a = b := (sq_eq_sq₀ ha.le hb.le).1 (by
    linear_combination (a * Real.sin α + b * Real.sin β) * h1 +
      (a * Real.cos α + b * Real.cos β) * h2 - a ^ 2 * Real.sin_sq_add_cos_sq α +
      b ^ 2 * Real.sin_sq_add_cos_sq β)
  subst hab
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ ha.ne' h2) (mul_left_cancel₀ ha.ne' h1))
  exact ⟨n, by linarith⟩

/-- **The angles of the three lanes during the half turn.** -/
theorem exists_halfTurnAngles (hΦs : ContDiff ℝ ∞ Φ) (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) :
    ∃ (δ : ℤ) (φm φ0 φp : ℝ → ℝ), Continuous φm ∧ Continuous φ0 ∧ Continuous φp ∧
      (∀ c, ∃ κ : ℝ, 0 < κ ∧ (⟨2 * (halfTurnVec Φ (-1) c).re, (halfTurnVec Φ (-1) c).im⟩ : ℂ) =
        κ • angleDir (φm c)) ∧
      (∀ c, ∃ κ : ℝ, 0 < κ ∧ (⟨-1 * (halfTurnVec Φ 0 c).re, (halfTurnVec Φ 0 c).im⟩ : ℂ) =
        κ • angleDir (φ0 c)) ∧
      (∀ c, ∃ κ : ℝ, 0 < κ ∧ (⟨2 * (halfTurnVec Φ 1 c).re, (halfTurnVec Φ 1 c).im⟩ : ℂ) =
        κ • angleDir (φp c)) ∧
      φm 0 = laneAngle 2 (laneVec Φ (-1)) + 2 * π * δ ∧
      φm 1 = laneAngle 2 (laneVec Φ 1) + π ∧
      φ0 0 = laneAngle (-1) (laneVec Φ 0) + 2 * π ∧
      φ0 1 = laneAngle (-1) (laneVec Φ 0) + π ∧
      φp 0 = laneAngle 2 (laneVec Φ 1) - 2 * π * δ ∧
      φp 1 = laneAngle 2 (laneVec Φ (-1)) + π := by
  obtain ⟨g, hg, hge⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall _ _)
    (contDiff_invFun_fderiv hΦs hΦ).continuous.continuousOn fun z _ h => by
      have h1 : fderiv ℝ Φ z (invFun (fderiv ℝ Φ z) Complex.I) = Complex.I :=
        invFun_eq ((LinearMap.equivOfDetNeZero _ (hΦ z)).surjective Complex.I)
      rw [h, map_zero] at h1
      exact Complex.I_ne_zero h1.symm
  have hmem : ∀ (y : ℝ), |y| ≤ 1 → ∀ c, turnUnit c * y ∈ closedBall (0 : ℂ) 1 := fun y hy c => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_turnUnit, one_mul, Complex.norm_real]
    exact hy
  set ψ : ℝ → ℝ → ℝ := fun y c => (g (turnUnit c * y)).im - π * c
  have hψc : ∀ y, |y| ≤ 1 → Continuous (ψ y) := fun y hy =>
    (Complex.continuous_im.comp (hg.comp_continuous
      (contDiff_turnUnit.continuous.mul continuous_const) (hmem y hy))).sub
        (continuous_const.mul continuous_id)
  have hv : ∀ y, |y| ≤ 1 → ∀ c, ∃ r : ℝ, 0 < r ∧
      (halfTurnVec Φ y c).re = r * Real.cos (ψ y c) ∧
      (halfTurnVec Φ y c).im = r * Real.sin (ψ y c) := fun y hy c => by
    refine ⟨Real.exp (g (turnUnit c * y)).re, Real.exp_pos _, ?_⟩
    have e : halfTurnVec Φ y c =
        Complex.exp (g (turnUnit c * y) - ((π * c : ℝ) : ℂ) * Complex.I) := by
      rw [halfTurnVec, Complex.exp_sub, ← hge _ (hmem y hy c), ← turnUnit, div_eq_mul_inv, mul_comm]
    rw [e, Complex.exp_re, Complex.exp_im]
    simp [ψ]
  have hm : |(-1 : ℝ)| ≤ 1 := by norm_num
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  -- the principal angles at the start
  have hL : ∀ {G y : ℝ} {T : ℝ → ℝ}, G ≠ 0 → |y| ≤ 1 → (∀ {r : ℝ}, 0 < r → ∀ t, ∃ κ : ℝ, 0 < κ ∧
      (⟨G * (r * Real.cos t), r * Real.sin t⟩ : ℂ) = κ • angleDir (T t)) →
      ∃ n : ℤ, laneAngle G (laneVec Φ y) = T (ψ y 0) + 2 * π * n := fun {G y T} hG hy hT => by
    obtain ⟨r, hr, hre, him⟩ := hv y hy 0
    obtain ⟨κ, hκ, hκe⟩ := hT hr (ψ y 0)
    obtain ⟨κ', hκ', hκe'⟩ := exists_eq_smul_angleDir hG (halfTurnVec_ne_zero hΦ y 0) 0
    rw [Int.cast_zero, mul_zero, add_zero, hre, him, hκe, halfTurnVec_zero] at hκe'
    exact exists_eq_add_of_smul_angleDir hκ' hκ hκe'.symm
  obtain ⟨nm, hnm⟩ := hL two_ne_zero hm exists_eq_smul_outerAngle
  obtain ⟨n0, hn0⟩ := hL (by norm_num) h0 exists_eq_smul_middleAngle
  obtain ⟨np, hnp⟩ := hL two_ne_zero h1 exists_eq_smul_outerAngle
  have hswap : ∀ y : ℝ, ψ y 1 = ψ (-y) 0 - π := fun y => by
    simp [ψ, turnUnit_one, turnUnit_zero]
  have hshift : ∀ (θ : ℝ) (n : ℤ), angleDir (θ + 2 * π * n) = angleDir θ := fun θ n => by
    rw [angleDir, angleDir, show 2 * π * (n : ℝ) = n * (2 * π) by ring, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi]
  refine ⟨np - nm, fun c => outerAngle (ψ (-1) c) + 2 * π * np,
    fun c => ψ 0 c - π / 2 + 2 * π * (n0 + 1 : ℤ),
    fun c => outerAngle (ψ 1 c) + 2 * π * nm,
    (continuous_outerAngle.comp (hψc _ hm)).add continuous_const,
    ((hψc _ h0).sub continuous_const).add continuous_const,
    (continuous_outerAngle.comp (hψc _ h1)).add continuous_const,
    fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hre, him⟩ := hv (-1) hm c
    rw [hre, him, hshift]
    exact exists_eq_smul_outerAngle hr _
  · obtain ⟨r, hr, hre, him⟩ := hv 0 h0 c
    rw [hre, him, hshift]
    exact exists_eq_smul_middleAngle hr _
  · obtain ⟨r, hr, hre, him⟩ := hv 1 h1 c
    rw [hre, him, hshift]
    exact exists_eq_smul_outerAngle hr _
  · rw [hnm]
    push_cast
    ring
  · simp only [hnp, hswap, neg_neg, outerAngle_sub_pi]
    ring
  · rw [hn0]
    push_cast
    ring
  · simp only [hn0, hswap, neg_zero]
    push_cast
    ring
  · rw [hnp]
    push_cast
    ring
  · simp only [hnm, hswap, outerAngle_sub_pi]
    ring

end Lasagna.TwistModel

end
