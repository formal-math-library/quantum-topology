import Canon.Lemmas.FurtherNotions.WeilPetersson.AxisWeight
import Canon.Lemmas.FurtherNotions.WeilPetersson.ByParts
import Canon.Lemmas.FurtherNotions.WeilPetersson.Potential
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# A function of the distance with compact support

The function `closeness z w = max 0 (2 - cosh d)` of the distance `d` of two points of the upper
half-plane vanishes when the points are far from each other, and its square is continuously
differentiable.  The derivative by one of the points changes its sign when the other one is
reflected in it, so its mean over all positions of the other point is zero.

## Main results

* `FurtherNotions.WeilPetersson.beltrami_closeness_sq`: the derivative by `z̄`.
* `FurtherNotions.WeilPetersson.integral_beltrami_closeness_sq`: its integral over the other point.
* `FurtherNotions.WeilPetersson.exists_integral_closeness_sq`: the integral of the function itself.
-/

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups Topology ComplexConjugate

namespace FurtherNotions.WeilPetersson

/-! ### The square of the positive part -/

/-- The derivative of the square of the positive part. -/
theorem hasDerivAt_max_sq (s : ℝ) : HasDerivAt (fun s : ℝ => max 0 s ^ 2) (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [max_eq_left (le_of_lt ht), zero_pow two_ne_zero]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound 1 (.of_forall fun t => ?_))
      (Asymptotics.isLittleO_pow_id one_lt_two)
    have h : |max 0 t| ≤ |t| := by
      rcases le_total 0 t with h | h <;> simp [h]
    simpa using sq_le_sq.2 (by simpa using h)
  · rw [max_eq_right h.le]
    refine ((hasDerivAt_pow 2 s).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [max_eq_right (le_of_lt ht)]

/-- The square of the positive part is continuously differentiable. -/
theorem contDiff_max_sq : ContDiff ℝ 1 fun s : ℝ => max 0 s ^ 2 := by
  refine contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_max_sq s).differentiableAt, ?_⟩
  rw [funext fun s => (hasDerivAt_max_sq s).deriv]
  fun_prop

/-! ### The closeness of two points -/

/-- A function of two points that vanishes when they are far from each other. -/
noncomputable def closeness (z w : ℍ) : ℝ := max 0 (2 - Real.cosh (dist z w))

/-- The closeness is invariant. -/
theorem closeness_smul (g : SL(2, ℝ)) (z w : ℍ) : closeness (g • z) (g • w) = closeness z w := by
  rw [closeness, closeness, dist_smul]

/-- The closeness depends continuously on both points. -/
@[fun_prop]
theorem continuous_closeness : Continuous fun x : ℍ × ℍ => closeness x.1 x.2 := by
  unfold closeness
  fun_prop

/-- The closeness in coordinates. -/
theorem two_sub_cosh_eq (z w : ℍ) : 2 - Real.cosh (dist z w) =
    1 - ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * z.im * w.im) := by
  rw [cosh_dist, Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  simp only [coe_re, coe_im]
  ring

/-- The closeness is bounded by the nearness. -/
theorem closeness_le (z w : ℍ) : closeness z w ≤ 4 * nearness z w := by
  have h1 := Real.one_le_cosh (dist z w)
  rw [closeness, nearness, mul_one_div, le_div_iff₀ (by positivity)]
  rcases le_total (2 - Real.cosh (dist z w)) 0 with h | h
  · rw [max_eq_left h, zero_mul]
    norm_num
  · rw [max_eq_right h]
    nlinarith [mul_nonneg h (sq_nonneg (Real.cosh (dist z w)))]

/-! ### The derivative -/

/-- The derivative of the expression for the closeness. -/
theorem hasFDerivAt_two_sub_cosh (z w : ℍ) :
    HasFDerivAt (fun ζ : ℂ => 1 - ((ζ.re - w.re) ^ 2 + (ζ.im - w.im) ^ 2) / (2 * ζ.im * w.im))
      ((-(z.re - w.re) / (z.im * w.im)) • Complex.reCLM +
        (((z.re - w.re) ^ 2 - z.im ^ 2 + w.im ^ 2) / (2 * z.im ^ 2 * w.im)) • Complex.imCLM)
      (z : ℂ) := by
  have hz := z.im_ne_zero
  have hw := w.im_ne_zero
  have hre : HasFDerivAt Complex.re Complex.reCLM (z : ℂ) := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM (z : ℂ) := Complex.imCLM.hasFDerivAt
  have hinv : HasFDerivAt (fun ζ : ℂ => ζ.im⁻¹) ((-(z.im ^ 2)⁻¹) • Complex.imCLM) (z : ℂ) :=
    (hasDerivAt_inv hz).comp_hasFDerivAt (z : ℂ) him
  have h1 := ((((hre.sub_const w.re).pow 2).add ((him.sub_const w.im).pow 2)).mul
    (hinv.const_mul (2 * w.im)⁻¹)).const_sub 1
  refine (h1.congr_of_eventuallyEq (.of_forall fun ζ => ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.mul_apply, div_eq_mul_inv, mul_inv]
    ring
  · ext v
    simp
    field_simp
    ring

/-- The square of the closeness to a point, in the coordinate of `ℂ`. -/
theorem closeness_sq_comp_ofComplex (w : ℍ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ((fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) ∘ ofComplex) ζ =
      ((max 0 (1 - ((ζ.re - w.re) ^ 2 + (ζ.im - w.im) ^ 2) / (2 * ζ.im * w.im)) ^ 2 : ℝ) : ℂ) := by
  rw [Function.comp_apply, closeness, two_sub_cosh_eq, ofComplex_apply_of_im_pos hζ]
  rfl

/-- The square of the closeness to a point is continuously differentiable. -/
theorem contDiffOn_closeness_sq (w : ℍ) :
    ContDiffOn ℝ 1 ((fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) ∘ ofComplex) {z | 0 < z.im} := by
  have h : ContDiffOn ℝ 1 (fun ζ : ℂ =>
      1 - ((ζ.re - w.re) ^ 2 + (ζ.im - w.im) ^ 2) / (2 * ζ.im * w.im)) {z | 0 < z.im} := by
    have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
    refine contDiffOn_const.sub (ContDiffOn.div ?_ ?_ fun ζ hζ => ?_)
    · exact (((hre.sub contDiff_const).pow 2).add ((him.sub contDiff_const).pow 2)).contDiffOn
    · exact ((contDiff_const.mul him).mul contDiff_const).contDiffOn
    · have : 0 < ζ.im := hζ
      have := w.im_pos
      positivity
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiff_max_sq.comp_contDiffOn h)).congr
    fun ζ hζ => closeness_sq_comp_ofComplex w hζ

/-- The derivative by `z̄` of the square of the closeness to a point. -/
theorem beltrami_closeness_sq (z w : ℍ) :
    beltrami (fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) z =
      closeness z w * (Complex.I * (z - w) * (z - conj (w : ℂ)) / (2 * w.im * z.im ^ 2)) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ)
    ((hasDerivAt_max_sq _).comp_hasFDerivAt (z : ℂ) (hasFDerivAt_two_sub_cosh z w)))
  have h := h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos) fun ζ hζ => closeness_sq_comp_ofComplex w hζ)
  have hz : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
  have hw : (w.im : ℂ) ≠ 0 := by exact_mod_cast w.im_ne_zero
  have hm : closeness z w = max 0 (1 - (((z : ℂ).re - w.re) ^ 2 + ((z : ℂ).im - w.im) ^ 2) /
      (2 * (z : ℂ).im * w.im)) := by
    rw [closeness, two_sub_cosh_eq]
    rfl
  rw [beltrami, h.fderiv, ← hm]
  have e1 : (z : ℂ) = z.re + z.im * Complex.I := (Complex.re_add_im _).symm
  have e2 : (w : ℂ) = w.re + w.im * Complex.I := (Complex.re_add_im _).symm
  have e3 : conj (w : ℂ) = w.re - w.im * Complex.I := by
    rw [e2]
    simp [sub_eq_add_neg]
  have e4 : ((z : ℂ) - w) * (z - conj (w : ℂ)) = (z.re - w.re) ^ 2 - z.im ^ 2 + w.im ^ 2 +
      2 * z.im * (z.re - w.re) * Complex.I := by
    rw [e3, e2, e1]
    linear_combination ((z.im : ℂ) ^ 2 - w.im ^ 2) * Complex.I_sq
  rw [mul_assoc Complex.I, e4]
  simp
  field_simp
  linear_combination (-2 * (closeness z w : ℂ) * z.im * (z.re - w.re)) * Complex.I_sq

/-- The derivative depends continuously on both points. -/
theorem continuous_beltrami_closeness_sq :
    Continuous fun x : ℍ × ℍ => beltrami (fun z => ((closeness z x.2 ^ 2 : ℝ) : ℂ)) x.1 := by
  simp only [beltrami_closeness_sq]
  have h1 : Continuous fun x : ℍ × ℍ => (x.1 : ℂ) := by fun_prop
  have h2 : Continuous fun x : ℍ × ℍ => (x.2 : ℂ) := by fun_prop
  have h3 : Continuous fun x : ℍ × ℍ => (x.1.im : ℂ) := by fun_prop
  have h4 : Continuous fun x : ℍ × ℍ => (x.2.im : ℂ) := by fun_prop
  refine (Complex.continuous_ofReal.comp continuous_closeness).mul (Continuous.div ?_ ?_ ?_)
  · fun_prop
  · fun_prop
  · intro x
    have := x.1.im_ne_zero
    have := x.2.im_ne_zero
    simpa using ⟨x.2.im_ne_zero, x.1.im_ne_zero⟩

/-- The derivative when both points are moved. -/
theorem beltrami_closeness_sq_smul (g : SL(2, ℝ)) (z w : ℍ) :
    beltrami (fun z => ((closeness z (g • w) ^ 2 : ℝ) : ℂ)) (g • z) =
      beltrami (fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) z * conj (denom g z) ^ 2 := by
  have hd : conj (denom g z) ^ 2 ≠ 0 := pow_ne_zero 2 ((map_ne_zero _).2 (denom_ne_zero _ z))
  have h := beltrami_comp_smul (f := fun z => ((closeness z (g • w) ^ 2 : ℝ) : ℂ)) (z := z) g
    (((contDiffOn_closeness_sq (g • w)).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds (g • z).im_pos)).differentiableAt one_ne_zero)
  simp only [closeness_smul] at h
  rw [h, div_mul_cancel₀ _ hd]

/-- The reflection in a point of the upper half-plane. -/
theorem exists_reflection (z : ℍ) : ∃ σ : SL(2, ℝ), σ • z = z ∧ denom σ z = Complex.I := by
  have hz := z.im_ne_zero
  let σ : SL(2, ℝ) := ⟨!![z.re / z.im, -(z.re ^ 2 + z.im ^ 2) / z.im; 1 / z.im, -z.re / z.im], by
    rw [Matrix.det_fin_two_of]
    field_simp
    ring⟩
  have hz' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz
  have e1 : (z : ℂ) = z.re + z.im * Complex.I := (Complex.re_add_im _).symm
  have hd : denom σ z = Complex.I := by
    have h : denom σ z = ((1 / z.im : ℝ) : ℂ) * z + ((-z.re / z.im : ℝ) : ℂ) := rfl
    rw [h, e1]
    push_cast
    field_simp
    ring
  refine ⟨σ, UpperHalfPlane.ext (mul_right_cancel₀ Complex.I_ne_zero ?_), hd⟩
  have h := coe_smul_mul_denom σ z
  rw [hd] at h
  rw [h]
  change ((z.re / z.im : ℝ) : ℂ) * z + ((-(z.re ^ 2 + z.im ^ 2) / z.im : ℝ) : ℂ) = _
  rw [e1]
  push_cast
  field_simp
  linear_combination (-(z.im : ℂ) ^ 2) * Complex.I_sq

/-- **The mean of the derivative** over all positions of the other point is zero. -/
theorem integral_beltrami_closeness_sq (z : ℍ) :
    ∫ w, beltrami (fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) z = 0 := by
  obtain ⟨σ, h1, h2⟩ := exists_reflection z
  have h := integral_smul_eq_self (μ := (volume : Measure ℍ))
    (fun w => beltrami (fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) z) (g := σ)
  have h3 : ∀ w, beltrami (fun z => ((closeness z (σ • w) ^ 2 : ℝ) : ℂ)) z =
      -beltrami (fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) z := fun w => by
    have := beltrami_closeness_sq_smul σ z w
    rw [h1, h2] at this
    rw [this]
    simp
  simp only [h3, integral_neg] at h
  exact self_eq_neg.1 h.symm

/-- The derivative is bounded by the nearness. -/
theorem norm_beltrami_closeness_sq_le (z w : ℍ) :
    ‖beltrami (fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) z‖ * z.im ≤ 8 * nearness z w := by
  have hz := z.im_pos
  have hw := w.im_pos
  have hc : 0 ≤ closeness z w := le_max_left _ _
  have h1 : ‖(z : ℂ) - w‖ ^ 2 = 2 * z.im * w.im * (Real.cosh (dist z w) - 1) := by
    rw [cosh_dist, dist_eq_norm]
    field_simp
    ring
  have h2 : ‖(z : ℂ) - conj (w : ℂ)‖ ^ 2 = ‖(z : ℂ) - w‖ ^ 2 + 4 * z.im * w.im := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, coe_re, coe_im]
    ring
  have h3 : ‖beltrami (fun z => ((closeness z w ^ 2 : ℝ) : ℂ)) z‖ * z.im =
      closeness z w * (‖(z : ℂ) - w‖ * ‖(z : ℂ) - conj (w : ℂ)‖) / (2 * w.im * z.im) := by
    rw [beltrami_closeness_sq]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
      Real.norm_of_nonneg hc, Real.norm_of_nonneg hz.le, Real.norm_of_nonneg hw.le]
    field_simp
  have h4 : closeness z w * (‖(z : ℂ) - w‖ * ‖(z : ℂ) - conj (w : ℂ)‖) ≤
      closeness z w * (4 * z.im * w.im) := by
    rcases le_total (2 - Real.cosh (dist z w)) 0 with h | h
    · rw [closeness, max_eq_left h, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hc
      have h5 : 0 ≤ z.im * w.im * (2 - Real.cosh (dist z w)) := by positivity
      nlinarith [sq_nonneg (‖(z : ℂ) - w‖ - ‖(z : ℂ) - conj (w : ℂ)‖)]
  have h5 := closeness_le z w
  rw [h3, div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hz hw]

/-- The points close to a given one form a bounded set. -/
theorem hasCompactSupport_closeness (w : ℍ) : HasCompactSupport fun z => closeness z w := by
  refine HasCompactSupport.intro (isCompact_closedBall w 2) fun z hz => max_eq_left ?_
  have h1 : 2 < dist z w := by simpa using hz
  have h2 := Real.self_le_sinh_iff.2 (dist_nonneg (x := z) (y := w))
  have h3 := Real.sinh_lt_cosh (dist z w)
  linarith

/-- **The integral of the square of the closeness** is positive and does not depend on the point. -/
theorem exists_integral_closeness_sq :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ∫ w, closeness z w ^ 2 = c := by
  have hsymm : ∀ z w, closeness z w = closeness w z := fun z w => by
    rw [closeness, closeness, dist_comm]
  refine ⟨∫ w, closeness I w ^ 2, ?_, fun z => ?_⟩
  · simp only [hsymm I]
    have hc : Continuous fun w => closeness w I ^ 2 :=
      (continuous_closeness.comp (continuous_id.prodMk continuous_const)).pow 2
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ (fun w => sq_nonneg _) (x := I) ?_
    · exact (hasCompactSupport_closeness I).comp_left (g := fun s : ℝ => s ^ 2) (by simp)
    · norm_num [closeness]
  · obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℝ), g • I = z := MulAction.exists_smul_eq _ _ _
    rw [← integral_smul_eq_self (μ := (volume : Measure ℍ)) (fun w => closeness (g • I) w ^ 2)
      (g := g)]
    simp only [closeness_smul]

end FurtherNotions.WeilPetersson
