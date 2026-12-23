/-
A holomorphic function on the half plane for the discs of the round circle.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Winding
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Decay

/-!
# The height of the discs of the round circle

There is a holomorphic function on the upper half plane, smooth up to the boundary, whose imaginary
part at the real number `x` is `-x / √(R² + R)` with `R = √(1 + x²)`, and that approaches
`(2 / π) log z - i` at infinity.

## Main result

* `KnotContact.exists_unknotHeight`
-/

open Set Filter StableMappingClass.Moduli
open scoped ContDiff Topology ComplexConjugate
open Complex (I)

noncomputable section

namespace KnotContact

/-- The length of `(1, z)`. -/
def liftedNorm (z : ℂ) : ℝ :=
  √(1 + ‖z‖ ^ 2)

/-- The cosine of an angle that turns from `0` to `π` along the real line. -/
def turningCos (z : ℂ) : ℝ :=
  z.re / √(liftedNorm z ^ 2 + liftedNorm z)

theorem liftedNorm_pos (z : ℂ) : 0 < liftedNorm z := Real.sqrt_pos.2 (by positivity)

theorem contDiff_turningCos : ContDiff ℝ ∞ turningCos := by
  have h1 : ContDiff ℝ ∞ liftedNorm :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity
  have h2 (z : ℂ) : 0 < liftedNorm z ^ 2 + liftedNorm z := by
    have := liftedNorm_pos z
    positivity
  exact Complex.reCLM.contDiff.div (((h1.pow 2).add h1).sqrt fun z => (h2 z).ne') fun z =>
    (Real.sqrt_pos.2 (h2 z)).ne'

/-- The denominator of the cosine as a function of the inverse of the norm. -/
def turningRoot (y : ℝ) : ℝ :=
  √(1 + y ^ 2 + y * √(1 + y ^ 2))

theorem turningRoot_arg_pos (y : ℝ) : 0 < 1 + y ^ 2 + y * √(1 + y ^ 2) := by
  have h3 : |y| < √(1 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
  have h4 := Real.sq_sqrt (show 0 ≤ 1 + y ^ 2 by positivity)
  nlinarith [neg_abs_le y, abs_nonneg y]

theorem turningRoot_pos (y : ℝ) : 0 < turningRoot y := Real.sqrt_pos.2 (turningRoot_arg_pos y)

theorem contDiff_turningRoot : ContDiff ℝ ∞ turningRoot := by
  have h := contDiff_id (𝕜 := ℝ) (E := ℝ) (n := ∞)
  exact ((contDiff_const.add (h.pow 2)).add (h.mul ((contDiff_const.add (h.pow 2)).sqrt
    fun y => by positivity))).sqrt fun y => (turningRoot_arg_pos y).ne'

theorem liftedNorm_eq {z : ℂ} (hz : z ≠ 0) : liftedNorm z = ‖z‖ * √(1 + ‖z‖⁻¹ ^ 2) := by
  have h := norm_pos_iff.2 hz
  rw [liftedNorm]
  nth_rw 2 [← Real.sqrt_sq h.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring

theorem turningCos_eq {z : ℂ} (hz : z ≠ 0) : turningCos z = z.re / ‖z‖ / turningRoot ‖z‖⁻¹ := by
  have h := norm_pos_iff.2 hz
  rw [turningCos, div_div]
  congr 1
  rw [turningRoot]
  nth_rw 1 [← Real.sqrt_sq h.le]
  rw [← Real.sqrt_mul (sq_nonneg _), liftedNorm_eq hz]
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- A function with the boundary values and the limit of the height. -/
def heightModel (z : ℂ) : ℂ :=
  (2 / Real.pi : ℝ) * cutLog z -
    (turningCos z + Real.smoothTransition (‖z‖ - 1) * (1 - z.re / ‖z‖) : ℝ) * I

theorem contDiffOn_heightModel : ContDiffOn ℝ ∞ heightModel upperHalf := by
  have h : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (‖z‖ - 1) * (1 - z.re / ‖z‖) := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    rcases eq_or_ne z 0 with rfl | h0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with v hv
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [mem_ball_zero_iff.1 hv]), zero_mul]
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp z
        ((contDiffAt_norm ℝ h0).sub contDiffAt_const)).mul (contDiffAt_const.sub
          (Complex.reCLM.contDiff.contDiffAt.div (contDiffAt_norm ℝ h0) (norm_ne_zero_iff.2 h0)))
  exact (contDiffOn_const.mul contDiffOn_cutLog).sub
    ((Complex.ofRealCLM.contDiff.comp (contDiff_turningCos.add h)).contDiffOn.mul contDiffOn_const)

/-- On the real line the imaginary part is the negative of the cosine. -/
theorem im_heightModel (x : ℝ) : (heightModel x).im = -turningCos x := by
  have h : 2 / Real.pi * (cutLog x).im = Real.smoothTransition (|x| - 1) * (1 - x / |x|) := by
    have hp := Real.pi_pos
    rw [cutLog, Complex.norm_real, Real.norm_eq_abs, Complex.smul_im, smul_eq_mul]
    rcases lt_trichotomy x 0 with h | rfl | h
    · have e : (x : ℂ) = Complex.exp ((Real.log (-x) : ℝ) + Real.pi * I) := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
        simp
      rw [e, halfLog_exp (by simp [hp.le]) (by simp), abs_of_neg h, div_neg, div_self h.ne]
      simp
      field_simp
      ring
    · simp [Real.smoothTransition.zero_of_nonpos]
    · rw [← Real.exp_log h, Complex.ofReal_exp, halfLog_exp (by simp) (by simp [hp.le]),
        ← Real.exp_log h]
      simp
  simp only [heightModel, Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im,
    mul_one, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, h]
  ring

/-- The model approaches `(2 / π) log z - i`. -/
theorem isExpBelow_heightModel : IsExpBelow 0 fun w =>
    heightModel (Complex.exp w) - ((2 / Real.pi : ℝ) * w - I) := by
  refine isExpBelow_zero_iff.2 ⟨?_, ?_⟩
  · exact (contDiffOn_heightModel.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn
      mapsTo_exp_upperHalf).sub ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
  have hd := isExpBelow_zero_iff.1 (isExpBelow_of_bound (isExpBound_exp (-1)) neg_one_lt_zero)
  set ρ : ℝ × ℂ → ℝ := fun p => Real.cos p.1 * p.2.re - Real.sin p.1 * p.2.im with hρ
  have hρs : ContDiff ℝ ∞ ρ :=
    ((Real.contDiff_cos.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp contDiff_snd)).sub
      ((Real.contDiff_sin.comp contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_snd))
  refine isExpDecaying_of_comp hd.2 hd.1 isOpen_univ (mem_univ _) (R := 1)
    (Φ := fun p => -(Real.cos p.1 / turningRoot (ρ p) - Real.cos p.1 : ℝ) * I) ?_
    (fun θ => by simp [hρ, turningRoot]) fun w hw hr => ⟨mem_univ _, ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.cos p.1 := Real.contDiff_cos.comp contDiff_fst
    exact ((Complex.ofRealCLM.contDiff.comp ((hc.div (contDiff_turningRoot.comp hρs) fun p =>
      (turningRoot_pos _).ne').sub hc)).neg.mul contDiff_const).contDiffOn
  · have hE := Real.exp_pos w.re
    have h3 : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
    have h4 : 2 ≤ Real.exp w.re := by linarith [Real.add_one_le_exp w.re]
    have h5 : ρ (w.im, Complex.exp ((-1 : ℝ) * w)) = (Real.exp w.re)⁻¹ := by
      simp only [hρ, Complex.exp_re, Complex.exp_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        neg_one_mul, Real.cos_neg, Real.sin_neg, Real.exp_neg]
      linear_combination (Real.exp w.re)⁻¹ * Real.cos_sq_add_sin_sq w.im
    rw [h5, heightModel, turningCos_eq (Complex.exp_ne_zero w), cutLog_of_two_le (h3 ▸ h4),
      halfLog_exp hw.1 hw.2, h3, Real.smoothTransition.one_of_one_le (by linarith), Complex.exp_re]
    field_simp
    push_cast
    ring

/-- **The height.** -/
theorem exists_unknotHeight : ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H upperHalf ∧
    (∀ z ∈ upperHalf, fderivWithin ℝ H upperHalf z 1 + I * fderivWithin ℝ H upperHalf z I = 0) ∧
    (∀ x : ℝ, (H x).im = -turningCos x) ∧
    IsExpBelow 0 fun w => H (Complex.exp w) - ((2 / Real.pi : ℝ) * w - I) := by
  have hs (v : ℂ) : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ heightModel upperHalf z v) upperHalf :=
    (contDiffOn_heightModel.fderivWithin uniqueDiffOn_upperHalf (by simp)).clm_apply
      contDiffOn_const
  set g : ℂ → ℂ := fun z => -(fderivWithin ℝ heightModel upperHalf z 1 +
    I * fderivWithin ℝ heightModel upperHalf z I) with hg
  have hd {z : ℂ} (hz : z ∈ upperHalf) : HasFDerivWithinAt heightModel
      (fderivWithin ℝ heightModel upperHalf z) upperHalf z :=
    ((contDiffOn_heightModel z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hb : IsExpBelow ((0 : ℕ) - 1 : ℝ) fun w => g (Complex.exp w) := by
    have h2 := isExpBelow_heightModel.fderiv.clm_comp (-(ContinuousLinearMap.apply ℝ ℂ 1 +
      (ContinuousLinearMap.mul ℝ ℂ I).comp (ContinuousLinearMap.apply ℝ ℂ I)))
    have h3 (n : ℕ) : IsExpBound n (-1) fun w => conj (Complex.exp ((-1 : ℝ) * w)) :=
      (isExpBound_exp (-1) n).clm_comp Complex.conjCLE.toContinuousLinearMap
    refine ((h2.mul h3).mono (by norm_num)).congr fun w hw => ?_
    have hz := mapsTo_exp_upperHalf hw
    have h4 := (hasFDerivWithinAt_comp_exp (hd hz)).fun_sub
      ((((hasDerivAt_id' w).const_mul ((2 / Real.pi : ℝ) : ℂ)).sub_const
        I).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have h6 (L : ℂ →L[ℝ] ℂ) (v : ℂ) : L v = v.re * L 1 + v.im * L I := by
      conv_lhs => rw [← Complex.re_add_im v, map_add, ← Complex.real_smul, ← mul_one (v.re : ℂ),
        ← Complex.real_smul, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have h7 : conj (Complex.exp w) * conj (Complex.exp ((-1 : ℝ) * w)) = 1 := by
      rw [← map_mul, ← Complex.exp_add]
      simp
    simp only [hg]
    rw [h4.fderivWithin (uniqueDiffOn_endStrip w hw)]
    generalize fderivWithin ℝ heightModel upperHalf (Complex.exp w) = L at *
    simp only [neg_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_apply', mul_one,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, one_mul]
    rw [h6 L (Complex.exp w), h6 L (Complex.exp w * I), Complex.mul_I_re, Complex.mul_I_im]
    have h8 : conj (Complex.exp w) = (Complex.exp w).re - (Complex.exp w).im * I := by
      apply Complex.ext <;> simp
    rw [h8] at h7
    rw [Complex.ofReal_neg]
    linear_combination (L 1 + I * L I) * h7 + ((Complex.exp w).im * L I - (2 / Real.pi : ℝ)) *
      conj (Complex.exp ((-1 : ℝ) * w)) * Complex.I_mul_I
  obtain ⟨η, h1, h2, h3, h4⟩ := exists_real_solution 0 le_rfl one_lt_two
    (((hs 1).add (contDiffOn_const.mul (hs I))).neg) hb
  refine ⟨fun z => heightModel z + η z, contDiffOn_heightModel.add h1, fun z hz => ?_, fun x => ?_,
    ?_⟩
  · have hη := ((h1 z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [((hd hz).fun_add hη).fderivWithin (uniqueDiffOn_upperHalf z hz)]
    have := h3 z hz
    simp only [add_apply] at this ⊢
    linear_combination this
  · rw [Complex.add_im, im_heightModel, h2, add_zero]
  · refine (isExpBelow_heightModel.add (h4.mono (by norm_num))).congr fun w _ => ?_
    simp only [Pi.add_apply]
    ring

end KnotContact
