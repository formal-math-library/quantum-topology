/-
The standard cancelling pair far out.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellTube
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.RayMap

/-!
# The standard cancelling pair far out

The standard cancelling pair is given by a map from the half-space `ℝ⁴₊` off the segment of the axis
between the feet, in polar coordinates round the segment, to the half-space off a half-sphere, in
polar coordinates round it.  Seen from infinity this map is smooth and has the differential `1`.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_farGerm`: the map seen from infinity.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### The inverse of the half tube near the origin -/

section Tube

variable {x : EuclideanSpace ℝ (Fin 4)}

/-- Near the origin the denominators in the inverse of the half tube are positive. -/
theorem focalProduct_pos_of_abs_lt (h : |x 1| < 1) :
    0 < focalProduct x ∧ 0 < ‖x‖ ^ 2 + 1 - 2 * x 1 ∧ 0 < 1 - ‖x‖ ^ 2 + focalProduct x :=
  focalProduct_pos fun h1 => absurd h h1.not_gt

/-- Twice the coordinate along the axis is smooth. -/
theorem contDiff_two_mul_apply_one :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => 2 * x 1 :=
  contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1)

/-- The product of the distances from the points `-1` and `1` is smooth near the origin. -/
theorem contDiffAt_focalProduct (h : |x 1| < 1) : ContDiffAt ℝ ∞ focalProduct x := by
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 + 1 :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact ((h2.add contDiff_two_mul_apply_one).mul
    (h2.sub contDiff_two_mul_apply_one)).contDiffAt.sqrt
      (Real.sqrt_pos.1 (focalProduct_pos_of_abs_lt h).1).ne'

/-- The parameter of the half tube is smooth near the origin. -/
theorem contDiffAt_tubeTime (h : |x 1| < 1) : ContDiffAt ℝ ∞ tubeTime x := by
  obtain ⟨hm, hQ, -⟩ := focalProduct_pos_of_abs_lt h
  exact ((contDiffAt_const.mul ((contDiffAt_focalProduct h).div
    (((contDiff_norm_sq ℝ).add contDiff_const).sub contDiff_two_mul_apply_one).contDiffAt
      hQ.ne')).log (mul_pos four_pos (div_pos hm hQ)).ne').div_const _

/-- The point of the cross-section is smooth near the origin. -/
theorem contDiffAt_tubeOff (h : |x 1| < 1) : ContDiffAt ℝ ∞ tubeOff x :=
  (contDiffAt_const.div ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.add
    (contDiffAt_focalProduct h)) (focalProduct_pos_of_abs_lt h).2.2.ne').smul
    (contDiff_snd.comp axisSplit.contDiff).contDiffAt

/-- The square of the norm has the differential `0` at the origin. -/
theorem hasFDerivAt_norm_sq_zero : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2)
    (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 := by
  simpa using (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 4))).norm_sq

/-- The differential of twice the coordinate along the axis. -/
theorem hasFDerivAt_two_mul_apply_one : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => 2 * x 1)
    ((2 : ℝ) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) x :=
  (EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.const_mul 2

/-- The origin is halfway between the points `-1` and `1`. -/
theorem focalProduct_zero : focalProduct 0 = 1 := by
  simp [focalProduct]

/-- The product of the distances has the differential `0` at the origin. -/
theorem hasFDerivAt_focalProduct_zero :
    HasFDerivAt focalProduct (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 := by
  have h1 := hasFDerivAt_two_mul_apply_one (x := 0)
  have h2 := hasFDerivAt_norm_sq_zero.add_const 1
  have h3 : HasFDerivAt focalProduct _ 0 := ((h2.add h1).mul (h2.sub h1)).sqrt (by simp)
  exact h3.congr_fderiv (by simp)

/-- The differential of the parameter of the half tube at the origin. -/
theorem hasFDerivAt_tubeTime_zero : HasFDerivAt tubeTime ((2 * Real.log 2)⁻¹ •
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) 0 := by
  have h1 := ((hasFDerivAt_norm_sq_zero.add_const 1).sub
    (hasFDerivAt_two_mul_apply_one (x := 0))).log (by simp)
  have h2 := hasFDerivAt_focalProduct_zero.log (by simp [focalProduct_zero])
  have h3 := ((h2.sub h1).const_add (Real.log 4)).mul_const (Real.log 16)⁻¹
  have h4 : HasFDerivAt tubeTime _ 0 := h3.congr_of_eventuallyEq (by
    have : ∀ᶠ x : EuclideanSpace ℝ (Fin 4) in 𝓝 0, |x 1| < 1 := by
      refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
    filter_upwards [this] with x hx
    obtain ⟨hm, hQ, -⟩ := focalProduct_pos_of_abs_lt hx
    rw [tubeTime, Real.logb, Real.log_mul (by norm_num) (div_pos hm hQ).ne',
      Real.log_div hm.ne' hQ.ne', div_eq_mul_inv]
    rfl)
  refine h4.congr_fderiv ?_
  have h5 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [h5]
  ext v
  simp
  ring

/-- The origin is the middle of the core. -/
theorem tubeTime_zero : tubeTime 0 = 1 / 2 := by
  rw [tubeTime, focalProduct_zero, Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by simp),
    ← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp

/-- The differential of the point of the cross-section at the origin. -/
theorem hasFDerivAt_tubeOff_zero : HasFDerivAt tubeOff ((ContinuousLinearMap.snd ℝ ℝ Space).comp
    (axisSplit : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × Space)) 0 := by
  have h1 := ((contDiffAt_const (c := (2 : ℝ))).div ((contDiff_const.sub
    (contDiff_norm_sq ℝ)).contDiffAt.add (contDiffAt_focalProduct (x := 0) (by simp)))
      (focalProduct_pos_of_abs_lt (by simp)).2.2.ne').differentiableAt (n := ∞) (by simp)
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ Space).comp
    (axisSplit : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × Space)).hasFDerivAt (x := 0)
  have h3 : HasFDerivAt tubeOff _ 0 := h1.hasFDerivAt.smul h2
  refine h3.congr_fderiv ?_
  ext v
  norm_num [focalProduct_zero]

end Tube

/-! ### The cancelling pair seen from infinity -/

variable {c : ℝ}

/-- The map `ray` seen from infinity. -/
theorem axisSplit_halfInvert_ray (hc : 0 < c) (a : ℂ) (b : EuclideanHalfSpace 3) :
    axisSplit (halfInvert (ray c a b)).1 =
      (a.im / (c * (√(‖a‖ ^ 2 + (2 * c * ‖b.1‖) ^ 2) + a.re)),
        (2 / (√(‖a‖ ^ 2 + (2 * c * ‖b.1‖) ^ 2) + a.re)) • b.1) := by
  have h1 : axisSplit (ray c a b).1 =
      (c * a.im / rayDen c a b.1, (2 * c ^ 2 / rayDen c a b.1) • b.1) :=
    Prod.ext rfl (axisSplit_beside_snd _ _)
  have h4 : √(‖a‖ ^ 2 + (2 * c * ‖b.1‖) ^ 2) ^ 2 = a.re * a.re + a.im * a.im +
      (2 * c * ‖b.1‖) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [val_halfInvert, map_smul, h1]
  rcases eq_or_ne (rayDen c a b.1) 0 with h0 | h0
  · rw [rayDen, sub_eq_zero] at h0
    rw [h0] at h4
    have h5 : a.im = 0 := by nlinarith [sq_nonneg (2 * c * ‖b.1‖), mul_self_nonneg a.im]
    have h6 : (2 * c * ‖b.1‖) ^ 2 = 0 := by nlinarith
    have h7 : b.1 = 0 := by simpa [hc.ne'] using h6
    simp [h5, h7]
  · have h2 := congrArg Complex.re (coil_ray h0)
    rw [Complex.re_ofReal_mul] at h2
    change ‖(ray c a b).1‖ ^ 2 - c ^ 2 = _ at h2
    have h3 : ‖(ray c a b).1‖ ^ 2 =
        c ^ 2 * (√(‖a‖ ^ 2 + (2 * c * ‖b.1‖) ^ 2) + a.re) / rayDen c a b.1 := by
      rw [sub_eq_iff_eq_add.1 h2, ← sub_add_cancel √(‖a‖ ^ 2 + (2 * c * ‖b.1‖) ^ 2) a.re]
      change _ = c ^ 2 * (rayDen c a b.1 + a.re + a.re) / _
      field_simp
      ring
    rw [h3, Prod.smul_mk, smul_smul, smul_eq_mul]
    refine Prod.ext ?_ (congrArg (· • b.1) ?_) <;>
    · field_simp

/-- **The standard cancelling pair far out**: seen from infinity it is a smooth map with the
differential `1`. -/
theorem exists_farGerm : ∃ F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
    (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ F y) ∧ F 0 = 0 ∧
    fderiv ℝ F 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) ∧
    (∀ᶠ y in 𝓝 0, y 0 = 0 → F y 0 = 0) ∧
    ∀ᶠ q : ℝ × EuclideanHalfSpace 3 in 𝓝 (1 / 2, ⟨0, le_rfl⟩),
      (halfInvert (ray (Real.pi / (2 * Real.log 2)) (-Circle.exp (2 * Real.pi * q.1)) q.2)).1 =
        F (modelTube q.1 q.2).1 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c := Real.pi / (2 * Real.log 2)
  have hc : 0 < c := div_pos Real.pi_pos (by positivity)
  let M : EuclideanSpace ℝ (Fin 4) → ℝ := fun x =>
    √(1 + (2 * c) ^ 2 * ‖tubeOff x‖ ^ 2) - Real.cos (2 * Real.pi * tubeTime x)
  have hM : ∀ {x : EuclideanSpace ℝ (Fin 4)}, |x 1| < 1 → ContDiffAt ℝ ∞ M x := fun hx =>
    ((contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_tubeOff hx).norm_sq ℝ))).sqrt
      (by positivity)).sub (contDiffAt_const.mul (contDiffAt_tubeTime hx)).cos
  have ho : tubeOff 0 = 0 := by simp [tubeOff]
  have hπ : 2 * Real.pi * tubeTime 0 = Real.pi := by
    rw [tubeTime_zero]
    ring
  have hM0 : M 0 = 2 := by
    simp only [M, ho, hπ]
    norm_num
  let F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x =>
    axisSplit.symm (-Real.sin (2 * Real.pi * tubeTime x) / (c * M x), (2 / M x) • tubeOff x)
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin 4) in 𝓝 0, |x 1| < 1 ∧ M x ≠ 0 := by
    refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).and
      ((hM (by simp)).continuousAt.eventually_ne (by simp [hM0]))
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h1] with x ⟨hx, hMx⟩
    exact axisSplit.symm.contDiff.contDiffAt.comp x
      (((contDiffAt_const.mul (contDiffAt_tubeTime hx)).sin.neg.div
        (contDiffAt_const.mul (hM hx)) (mul_ne_zero hc.ne' hMx)).prodMk
        ((contDiffAt_const.div (hM hx) hMx).smul (contDiffAt_tubeOff hx)))
  · simp [F, ho, hπ]
  · have h2 : HasFDerivAt (fun x => -Real.sin (2 * Real.pi * tubeTime x)) _ 0 :=
      (hasFDerivAt_tubeTime_zero.const_mul (2 * Real.pi)).sin.neg
    have h3 : DifferentiableAt ℝ (fun x => (c * M x)⁻¹) 0 :=
      ((contDiffAt_const.mul (hM (x := 0) (by simp))).inv (by simp [hM0, hc.ne'])).differentiableAt
        (n := ∞) (by simp)
    have h4 : DifferentiableAt ℝ (fun x => 2 / M x) 0 :=
      ((contDiffAt_const.div (hM (x := 0) (by simp)) (by simp [hM0]))).differentiableAt
        (n := ∞) (by simp)
    have h5 : HasFDerivAt F _ 0 := axisSplit.symm.hasFDerivAt.comp 0
      ((h2.mul h3.hasFDerivAt).prodMk (h4.hasFDerivAt.smul hasFDerivAt_tubeOff_zero))
    rw [h5.fderiv]
    refine ContinuousLinearMap.ext fun v => axisSplit.injective (Prod.ext ?_ ?_)
    · suffices 2⁻¹ * c⁻¹ * (2 * Real.pi * ((Real.log 2)⁻¹ * 2⁻¹ * v 1)) = (axisSplit v).1 by
        simpa [hM0, hπ]
      rw [axisSplit_apply]
      simp only [c]
      field_simp
    · simp [hM0, ho]
  · refine Eventually.of_forall fun y hy => ?_
    change axisSplit.symm _ 0 = 0
    rw [axisSplit_symm_apply_zero]
    change _ * (_ * (axisSplit y).2 0) = 0
    rw [axisSplit_apply]
    simp [hy]
  · refine Eventually.of_forall fun q => axisSplit.injective ?_
    rw [axisSplit_halfInvert_ray hc, axisSplit.apply_symm_apply]
    simp only [M, tubeTime_modelTube, tubeOff_modelTube, norm_neg, Circle.coe_exp, Complex.neg_re,
      Complex.neg_im, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, one_pow, mul_pow, ← sub_eq_add_neg]

end FurtherNotions.RelativeHandlebody

end
