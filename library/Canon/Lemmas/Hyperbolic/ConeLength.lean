/-
The distance of the model hyperbolic cone as the least length of a curve.
-/
import Canon.Hyperbolic.ConeManifold
import Canon.Lemmas.Hyperbolic.Branched.AxisChart
import Canon.Lemmas.Hyperbolic.Rigidity.HyperboloidLength

/-!
# Lengths of curves in the model hyperbolic cone

In cylindrical coordinates `(r, θ, ζ)`, with the angle `θ` counted modulo `α`, the model cone of
cone angle `α` has the metric `dr² + sinh² r dθ² + cosh² r dζ²`.  Its distance function, given by
the law of cosines, is the least length of a curve for this metric.

## Main definitions

* `Hyperbolic.ConeModel.speed`: the speed of a curve in this metric.
* `Hyperbolic.ConeModel.IsCurveLength`: the lengths of the curves between two points of the cone.

## Main results

* `Hyperbolic.HyperboloidCoord.metric_interp`: the explicit segments of the hyperboloid have
  constant speed.
* `Hyperbolic.ConeModel.metric_cylPoint`: the metric of the hyperboloid in cylindrical coordinates.
* `Hyperbolic.ConeModel.isLeast_coneDist`: the distance of the cone is the least length.
-/

noncomputable section

open Real Set MeasureTheory HypConvex
open scoped RealInnerProductSpace

namespace Hyperbolic.HyperboloidCoord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v w : E} {d : ℝ}

/-- The Lorentz product of two points interpolated by `sinh`. -/
theorem interp_mul_sub_inner (hd : 0 < d) (h : lorentzProd (lift v) (lift w) = cosh d) (s t : ℝ) :
    interp d (time v) (time w) s * interp d (time v) (time w) t -
      ⟪interp d v w s, interp d v w t⟫ = cosh ((s - t) * d) := by
  have hv := lorentzProd_lift_self v
  have hw := lorentzProd_lift_self w
  rw [lorentzProd_apply] at h hv hw
  simp only [lift] at h hv hw
  rw [← weight_inner hd s t, ← h]
  simp only [interp, smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v w]
  linear_combination (weight d s * weight d t) * hv + weight d (1 - s) * weight d (1 - t) * hw

/-- The last coordinate of an interpolated point. -/
theorem time_interp (hd : 0 < d) (h : lorentzProd (lift v) (lift w) = cosh d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : time (interp d v w t) = interp d (time v) (time w) t := by
  have h1 := interp_mul_sub_inner hd h t t
  rw [sub_self, zero_mul, cosh_zero, real_inner_self_eq_norm_sq] at h1
  have h2 : 0 ≤ interp d (time v) (time w) t :=
    add_nonneg (mul_nonneg (weight_nonneg hd.le ht) (time_pos v).le)
      (mul_nonneg (weight_nonneg hd.le ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩) (time_pos w).le)
  rw [time, Real.sqrt_eq_iff_eq_sq (by positivity) h2]
  linarith

/-- The distance of two points interpolated by `sinh`. -/
theorem lorentzProd_interp (hd : 0 < d) (h : lorentzProd (lift v) (lift w) = cosh d) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    lorentzProd (lift (interp d v w s)) (lift (interp d v w t)) = cosh ((s - t) * d) := by
  rw [lorentzProd_apply, ← interp_mul_sub_inner hd h, ← time_interp hd h hs, ← time_interp hd h ht]
  rfl

/-- Interpolation by `sinh` is smooth. -/
theorem contDiff_interp (L : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F) :
    ContDiff ℝ 1 (interp L a b) := by
  unfold interp weight
  fun_prop

/-- **Interpolation by `sinh` has constant speed.** -/
theorem metric_interp (hd : 0 < d) (h : lorentzProd (lift v) (lift w) = cosh d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : metric (interp d v w t) (deriv (interp d v w) t)
      (deriv (interp d v w) t) = d ^ 2 := by
  have hτ := fun s =>
    ((contDiff_interp d (time v) (time w)).differentiable one_ne_zero s).hasDerivAt
  have hσ := fun s => ((contDiff_interp d v w).differentiable one_ne_zero s).hasDerivAt
  have h1 : ∀ s t, deriv (interp d (time v) (time w)) s * interp d (time v) (time w) t -
      ⟪deriv (interp d v w) s, interp d v w t⟫ = sinh ((s - t) * d) * d := fun s t => by
    have h2 := ((hτ s).mul_const (interp d (time v) (time w) t)).sub
      ((hσ s).inner ℝ (hasDerivAt_const s (interp d v w t)))
    have h3 := (((hasDerivAt_id s).sub_const t).mul_const d).cosh
    simpa using h2.unique (h3.congr_of_eventuallyEq (.of_forall fun s =>
      interp_mul_sub_inner hd h s t))
  have h2 : deriv (interp d (time v) (time w)) t * deriv (interp d (time v) (time w)) t -
      ‖deriv (interp d v w) t‖ ^ 2 = -(d * d) := by
    have h3 := ((hτ t).const_mul (deriv (interp d (time v) (time w)) t)).sub
      ((hasDerivAt_const t (deriv (interp d v w) t)).inner ℝ (hσ t))
    have h4 := ((((hasDerivAt_id t).const_sub t).mul_const d).sinh).mul_const d
    simpa using h3.unique (h4.congr_of_eventuallyEq (.of_forall fun s => h1 t s))
  have h3 := h1 t t
  have h4 := (time_pos (interp d v w t)).ne'
  rw [sub_self, zero_mul, sinh_zero, zero_mul, ← time_interp hd h ht, real_inner_comm] at h3
  rw [metric_apply, ← time_sq, ← sub_eq_zero.1 h3, real_inner_self_eq_norm_sq]
  field_simp
  linarith

end Hyperbolic.HyperboloidCoord

namespace Hyperbolic.ConeModel

open HyperboloidCoord

/-- The point of the hyperboloid with cylindrical coordinates `(r, θ, ζ)`. -/
def cylPoint (r θ ζ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cosh r * sinh ζ, sinh r * cos θ, sinh r * sin θ]

/-- The last coordinate of this point. -/
theorem time_cylPoint (r θ ζ : ℝ) : time (cylPoint r θ ζ) = cosh r * cosh ζ := by
  rw [time, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [cylPoint, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination sinh r ^ 2 * cos_sq_add_sin_sq θ - cosh r ^ 2 * cosh_sq_sub_sinh_sq ζ -
    cosh_sq_sub_sinh_sq r

/-- The Lorentz product is given by the law of cosines. -/
theorem lorentzProd_cylPoint (r θ ζ r' θ' ζ' : ℝ) :
    lorentzProd (lift (cylPoint r θ ζ)) (lift (cylPoint r' θ' ζ')) =
      cylCosh (ζ - ζ') r r' (θ - θ') := by
  rw [lorentzProd_apply, lift, lift, time_cylPoint, time_cylPoint, PiLp.inner_apply, cylCosh,
    cosh_sub, cos_sub]
  simp only [cylPoint, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

/-- **The metric in cylindrical coordinates.** -/
theorem metric_cylPoint {r θ ζ : ℝ → ℝ} {r' θ' ζ' t : ℝ} {S : Set ℝ}
    (hr : HasDerivWithinAt r r' S t) (hθ : HasDerivWithinAt θ θ' S t)
    (hζ : HasDerivWithinAt ζ ζ' S t) :
    ∃ w, HasDerivWithinAt (fun t => cylPoint (r t) (θ t) (ζ t)) w S t ∧
      metric (cylPoint (r t) (θ t) (ζ t)) w w =
        r' ^ 2 + sinh (r t) ^ 2 * θ' ^ 2 + cosh (r t) ^ 2 * ζ' ^ 2 := by
  refine ⟨!₂[sinh (r t) * r' * sinh (ζ t) + cosh (r t) * (cosh (ζ t) * ζ'),
    cosh (r t) * r' * cos (θ t) + sinh (r t) * (-sin (θ t) * θ'),
    cosh (r t) * r' * sin (θ t) + sinh (r t) * (cos (θ t) * θ')], ?_, ?_⟩
  · rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact (hr.cosh.mul hζ.sinh).hasFDerivWithinAt.congr_fderiv (by ext; simp)
    · exact (hr.sinh.mul hθ.cos).hasFDerivWithinAt.congr_fderiv (by ext; simp)
    · exact (hr.sinh.mul hθ.sin).hasFDerivWithinAt.congr_fderiv (by ext; simp)
  · rw [metric_apply, ← time_sq, time_cylPoint]
    simp only [PiLp.inner_apply, cylPoint, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    have h1 := cosh_sq_sub_sinh_sq (r t)
    have h2 := cosh_sq_sub_sinh_sq (ζ t)
    have h3 := cos_sq_add_sin_sq (θ t)
    have h4 := (cosh_pos (r t)).ne'
    have h5 := (cosh_pos (ζ t)).ne'
    generalize cosh (r t) = C, sinh (r t) = D, cosh (ζ t) = A, sinh (ζ t) = B, cos (θ t) = c,
      sin (θ t) = e at *
    have h6 : (D * r' * B + C * (A * ζ')) * (C * B) + (C * r' * c + D * (-e * θ')) * (D * c) +
        (C * r' * e + D * (c * θ')) * (D * e) = C * A * (D * r' * A + C * B * ζ') := by
      linear_combination C * D * r' * (h3 - h2)
    have h7 : ((C * A) ^ 2)⁻¹ * (C * A * (D * r' * A + C * B * ζ') *
        (C * A * (D * r' * A + C * B * ζ'))) = (D * r' * A + C * B * ζ') ^ 2 := by
      field_simp
    rw [h6, h7]
    linear_combination (C ^ 2 * ζ' ^ 2 - D ^ 2 * r' ^ 2) * h2 +
      (C ^ 2 * r' ^ 2 + D ^ 2 * θ' ^ 2) * h3 + r' ^ 2 * h1

/-- The speed of the curve with polar coordinates `(r, θ, ζ)` in the metric
`dr² + sinh² r dθ² + cosh² r dζ²`. -/
def speed (r θ ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  √(derivWithin r (Icc 0 1) t ^ 2 + sinh (r t) ^ 2 * derivWithin θ (Icc 0 1) t ^ 2 +
    cosh (r t) ^ 2 * derivWithin ζ (Icc 0 1) t ^ 2)

/-- `ℓ` is the length of a piecewise `C¹` curve from `p` to `q` in the cone of cone angle `α`: the
pieces are given by polar coordinates, with the angle modulo `α`. -/
inductive IsCurveLength (α : ℝ) : ℂ × ℝ → ℂ × ℝ → ℝ → Prop
  | curve {r θ ζ : ℝ → ℝ} (hr : ContDiffOn ℝ 1 r (Icc 0 1)) (hθ : ContDiffOn ℝ 1 θ (Icc 0 1))
      (hζ : ContDiffOn ℝ 1 ζ (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ r t) :
      IsCurveLength α (conePolar α (r 0) (θ 0) (ζ 0)) (conePolar α (r 1) (θ 1) (ζ 1))
        (∫ t in (0 : ℝ)..1, speed r θ ζ t)
  | trans {p q s : ℂ × ℝ} {ℓ ℓ' : ℝ} (h : IsCurveLength α p q ℓ) (h' : IsCurveLength α q s ℓ') :
      IsCurveLength α p s (ℓ + ℓ')

variable {r θ ζ : ℝ → ℝ}

/-- The speed as the length of a vector tangent to the hyperboloid. -/
theorem exists_speed_eq (hr : ContDiffOn ℝ 1 r (Icc 0 1)) (hθ : ContDiffOn ℝ 1 θ (Icc 0 1))
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ w, HasDerivWithinAt (fun t => cylPoint (r t) (θ t) (ζ t)) w (Icc 0 1) t ∧
      speed r θ ζ t = √(metric (cylPoint (r t) (θ t) (ζ t)) w w) := by
  obtain ⟨w, hw, h⟩ := metric_cylPoint
    ((hr t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    ((hθ t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    ((hζ t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  exact ⟨w, hw, by rw [h, speed]⟩

/-- The speed of a `C¹` curve is continuous. -/
theorem continuousOn_speed (hr : ContDiffOn ℝ 1 r (Icc 0 1)) (hθ : ContDiffOn ℝ 1 θ (Icc 0 1))
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 1)) : ContinuousOn (speed r θ ζ) (Icc 0 1) := by
  have h1 := hr.continuousOn
  have h2 := hr.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have h3 := hθ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have h4 := hζ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  unfold speed
  fun_prop

/-- A curve is at least as long as the distance of its ends, also after its angle is shrunk. -/
theorem arcosh_cylCosh_le (hr : ContDiffOn ℝ 1 r (Icc 0 1)) (hθ : ContDiffOn ℝ 1 θ (Icc 0 1))
    (hζ : ContDiffOn ℝ 1 ζ (Icc 0 1)) {k : ℝ} (hk : k ^ 2 ≤ 1) :
    arcosh (cylCosh (ζ 0 - ζ 1) (r 0) (r 1) (k * θ 0 - k * θ 1)) ≤
      ∫ t in (0 : ℝ)..1, speed r θ ζ t := by
  have hθk : ContDiffOn ℝ 1 (fun t => k * θ t) (Icc 0 1) := contDiffOn_const.mul hθ
  have hσ : ContDiffOn ℝ 1 (fun t => cylPoint (r t) (k * θ t) (ζ t)) (Icc 0 1) := by
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    · exact hr.cosh.mul hζ.sinh
    · exact hr.sinh.mul hθk.cos
    · exact hr.sinh.mul hθk.sin
  have h5 : ∀ t, 0 ≤ speed r θ ζ t := fun t => Real.sqrt_nonneg _
  have h := ofReal_arcosh_le_lintegral zero_le_one hσ
  rw [lorentzProd_cylPoint] at h
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg h5),
    ofReal_integral_eq_lintegral_ofReal (continuousOn_speed hr hθ hζ).integrableOn_Icc
      (.of_forall h5)]
  refine h.trans (setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨w, hw, hm⟩ := exists_speed_eq hr hθk hζ ht
  rw [hw.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), ← hm]
  refine Real.sqrt_le_sqrt ?_
  rw [derivWithin_const_mul_field, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hk
    (mul_nonneg (sq_nonneg (sinh (r t))) (sq_nonneg (derivWithin θ (Icc 0 1) t)))]

variable {α : ℝ}

/-- The angle seen from the axis is at most the difference of the angles. -/
theorem coshDist_conePolar_le (hα : 0 < α) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (θ θ' ζ ζ' : ℝ) : coshDist α (conePolar α r θ ζ) (conePolar α r' θ' ζ') ≤
      cylCosh (ζ - ζ') r r' (InfiniteCone.gap θ θ') := by
  rw [coshDist, norm_conePolar_fst α hr, norm_conePolar_fst α hr', conePolar_snd, conePolar_snd]
  rcases hr.eq_or_lt with rfl | h
  · simp [cylCosh]
  rcases hr'.eq_or_lt with rfl | h'
  · simp [cylCosh]
  refine cylCosh_le_cylCosh _ hr hr' (angle_nonneg hα.le _ _) ?_ (InfiniteCone.gap_le_pi _ _)
  rcases le_or_gt |θ - θ'| (α / 2) with h1 | h1
  · exact (angle_conePolar_eq_gap hα h h' h1 ζ ζ').le
  · refine min_le_min_right π (le_trans ?_ h1.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Complex.abs_arg_le_pi
      ((conePolar α r θ ζ).1 * starRingEnd ℂ (conePolar α r' θ' ζ').1)]

/-- A curve in the cone is at least as long as the distance of its ends. -/
theorem rawDist_le_of_isCurveLength (hα : 0 < α) {p q : ℂ × ℝ} {ℓ : ℝ}
    (h : IsCurveLength α p q ℓ) : rawDist α p q ≤ ℓ := by
  induction h with
  | @curve r θ ζ hr hθ hζ h0 =>
    have hr0 := h0 0 (left_mem_Icc.2 zero_le_one)
    have hr1 := h0 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℝ, k ^ 2 ≤ 1 ∧
        |k * θ 0 - k * θ 1| = InfiniteCone.gap (θ 0) (θ 1) := by
      rcases le_or_gt |θ 0 - θ 1| π with h1 | h1
      · exact ⟨1, by norm_num, by rw [one_mul, one_mul, InfiniteCone.gap, min_eq_left h1]⟩
      · have h2 := pi_pos.trans h1
        refine ⟨π / |θ 0 - θ 1|, ?_, ?_⟩
        · exact pow_le_one₀ (by positivity) ((div_le_one h2).2 h1.le)
        · rw [← mul_sub, abs_mul, abs_of_pos (by positivity), div_mul_cancel₀ _ h2.ne',
            InfiniteCone.gap, min_eq_right h1.le]
    refine le_trans ?_ (arcosh_cylCosh_le hr hθ hζ hk)
    have h1 := one_le_cylCosh (ζ 0 - ζ 1) hr0 hr1 (k * θ 0 - k * θ 1)
    refine (arcosh_le_arcosh (one_pos.trans_le (one_le_coshDist _ _ _)) (one_pos.trans_le h1)).2
      ((coshDist_conePolar_le hα hr0 hr1 _ _ _ _).trans_eq ?_)
    rw [← hk', cylCosh, cylCosh, cos_abs]
  | trans _ _ h h' => exact (rawDist_triangle hα.le _ _ _).trans (add_le_add h h')

/-- A curve through the points interpolated between its ends is as long as their distance. -/
theorem isCurveLength_of_interp {d r₀ θ₀ ζ₀ r₁ θ₁ ζ₁ : ℝ} (hd : 0 < d)
    (h : cylCosh (ζ₀ - ζ₁) r₀ r₁ (θ₀ - θ₁) = cosh d) {ρ θ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ (Icc 0 1)) (hθ : ContDiffOn ℝ 1 θ (Icc 0 1))
    (hρ0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ρ t) (h0 : θ 0 = θ₀) (h1 : θ 1 = θ₁)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ρ t * Complex.exp (θ t * Complex.I) =
      interp d (sinh r₀ * Complex.exp (θ₀ * Complex.I)) (sinh r₁ * Complex.exp (θ₁ * Complex.I))
        t) :
    IsCurveLength α (conePolar α r₀ θ₀ ζ₀) (conePolar α r₁ θ₁ ζ₁) d := by
  set X := interp d (cosh r₀ * sinh ζ₀) (cosh r₁ * sinh ζ₁) with hX
  set r : ℝ → ℝ := fun t => arsinh (ρ t) with hr
  set ζ : ℝ → ℝ := fun t => arsinh (X t / cosh (r t)) with hζ
  have hr' : ContDiffOn ℝ 1 r (Icc 0 1) := hρ.arsinh
  have hζ' : ContDiffOn ℝ 1 ζ (Icc 0 1) :=
    ((contDiff_interp d _ _).contDiffOn.div hr'.cosh fun t _ =>
      (cosh_pos _).ne').arsinh
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1, cylPoint (r t) (θ t) (ζ t) =
      interp d (cylPoint r₀ θ₀ ζ₀) (cylPoint r₁ θ₁ ζ₁) t := fun t ht => by
    have h2 := hu t ht
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    simp [interp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      -Complex.ofReal_sinh] at h3 h4
    ext i
    fin_cases i
    · simp [cylPoint, hζ, mul_div_cancel₀, (cosh_pos (r t)).ne']
      simp [hX, interp]
    · simp [cylPoint, interp, hr, h3]
    · simp [cylPoint, interp, hr, h4]
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, speed r θ ζ t = d := fun t ht => by
    obtain ⟨w, hw, hm⟩ := exists_speed_eq hr' hθ hζ' ht
    have h2 := ((contDiff_interp d (cylPoint r₀ θ₀ ζ₀)
      (cylPoint r₁ θ₁ ζ₁)).differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
    rw [hm, (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hw (h2.congr hσ (hσ t ht)), hσ t ht,
      metric_interp hd ((lorentzProd_cylPoint _ _ _ _ _ _).trans h) ht, Real.sqrt_sq hd.le]
  have := IsCurveLength.curve (α := α) hr' hθ hζ' fun t ht => arsinh_nonneg_iff.2 (hρ0 t ht)
  rw [intervalIntegral.integral_congr (g := fun _ => d) fun t ht =>
    hs t (by rwa [uIcc_of_le zero_le_one] at ht)] at this
  have h2 := hu 0 (left_mem_Icc.2 zero_le_one)
  have h3 := hu 1 (right_mem_Icc.2 zero_le_one)
  rw [interp_zero hd, h0, mul_left_inj' (Complex.exp_ne_zero _)] at h2
  rw [interp_one hd, h1, mul_left_inj' (Complex.exp_ne_zero _)] at h3
  norm_cast at h2 h3
  have h4 : r 0 = r₀ := by rw [hr]; simp [h2]
  have h5 : r 1 = r₁ := by rw [hr]; simp [h3]
  have h6 : ζ 0 = ζ₀ := by
    simp only [hζ, h4, hX]
    rw [interp_zero hd, mul_div_cancel_left₀ _ (cosh_pos _).ne', arsinh_sinh]
  have h7 : ζ 1 = ζ₁ := by
    simp only [hζ, h5, hX]
    rw [interp_one hd, mul_div_cancel_left₀ _ (cosh_pos _).ne', arsinh_sinh]
  rw [h4, h5, h6, h7, h0, h1] at this
  simpa using this

/-- If the angle seen from the axis is `π`, a shortest path passes through the axis. -/
theorem exists_axis_between {p q : ℂ × ℝ} (hd : 0 < rawDist α p q)
    (h : angle α p.1 q.1 = π) :
    ∃ z : ℝ, rawDist α p (0, z) + rawDist α (0, z) q = rawDist α p q := by
  set d := rawDist α p q
  set v := cylPoint ‖p.1‖ 0 p.2
  set w := cylPoint ‖q.1‖ π q.2
  have hvw : lorentzProd (lift v) (lift w) = cosh d := by
    rw [lorentzProd_cylPoint, cosh_rawDist, coshDist, h, zero_sub, cylCosh_neg]
  have hc := contDiff_interp d (sinh ‖p.1‖) (-sinh ‖q.1‖)
  obtain ⟨t, ht, h0⟩ : ∃ t ∈ Icc (0 : ℝ) 1, interp d (sinh ‖p.1‖) (-sinh ‖q.1‖) t = 0 := by
    refine intermediate_value_Icc' zero_le_one hc.continuous.continuousOn ⟨?_, ?_⟩
    · rw [interp_one hd, neg_nonpos]
      exact sinh_nonneg_iff.2 (norm_nonneg _)
    · rw [interp_zero hd]
      exact sinh_nonneg_iff.2 (norm_nonneg _)
  refine ⟨arsinh (interp d v w t 0), ?_⟩
  have hσ : interp d v w t = cylPoint 0 0 (arsinh (interp d v w t 0)) := by
    ext i
    fin_cases i
    · simp [cylPoint]
    · simpa [cylPoint, interp, v, w] using h0
    · simp [cylPoint, interp, v, w]
  generalize arsinh (interp d v w t 0) = z at hσ
  have h1 := lorentzProd_interp hd hvw (left_mem_Icc.2 zero_le_one) ht
  have h2 := lorentzProd_interp hd hvw (right_mem_Icc.2 zero_le_one) ht
  rw [interp_zero hd, hσ, lorentzProd_cylPoint] at h1
  rw [interp_one hd, hσ, lorentzProd_cylPoint] at h2
  simp only [cylCosh, sinh_zero, cosh_zero, mul_zero, zero_mul, mul_one, sub_zero, zero_sub,
    neg_mul, cosh_neg] at h1 h2
  rw [rawDist_comm α (0, z), rawDist, rawDist, coshDist_axis_right, coshDist_axis_right, h1, h2,
    arcosh_cosh (mul_nonneg ht.1 hd.le), arcosh_cosh (mul_nonneg (sub_nonneg.2 ht.2) hd.le)]
  ring

/-- Two points seen from the axis in the same direction are joined by a curve as long as their
distance. -/
theorem isCurveLength_of_ray {d r₀ r₁ : ℝ} (hd : 0 < d) (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) (θ : ℝ)
    {ζ₀ ζ₁ : ℝ} (h : cylCosh (ζ₀ - ζ₁) r₀ r₁ 0 = cosh d) :
    IsCurveLength α (conePolar α r₀ θ ζ₀) (conePolar α r₁ θ ζ₁) d :=
  isCurveLength_of_interp hd (by rwa [sub_self])
    (contDiff_interp d (sinh r₀) (sinh r₁)).contDiffOn contDiffOn_const
    (fun t ht => add_nonneg (mul_nonneg (weight_nonneg hd.le ht) (sinh_nonneg_iff.2 h₀))
      (mul_nonneg (weight_nonneg hd.le ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩)
        (sinh_nonneg_iff.2 h₁))) rfl rfl
    fun t _ => by simp only [interp, smul_eq_mul, Complex.real_smul]; push_cast; ring

/-- Two points seen from the axis under an angle less than `π` are joined by a curve as long as
their distance. -/
theorem isCurveLength_of_abs_lt {d r₀ r₁ : ℝ} (hd : 0 < d) (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    {θ₀ θ₁ ζ₀ ζ₁ : ℝ} (hθ : |θ₁ - θ₀| < π) (h : cylCosh (ζ₀ - ζ₁) r₀ r₁ (θ₀ - θ₁) = cosh d) :
    IsCurveLength α (conePolar α r₀ θ₀ ζ₀) (conePolar α r₁ θ₁ ζ₁) d := by
  set u : ℝ → ℂ := interp d (sinh r₀ : ℂ) (sinh r₁ * Complex.exp ((θ₁ - θ₀ : ℝ) * Complex.I))
  have hu : ContDiff ℝ 1 u := contDiff_interp _ _ _
  have hs₀ := sinh_pos_iff.2 h₀
  have hs₁ := sinh_pos_iff.2 h₁
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Complex.slitPlane := fun t ht => by
    have hA := weight_nonneg hd.le ht
    have hB := weight_nonneg hd.le (t := 1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    have h1 := weight_inner hd t t
    rw [Complex.mem_slitPlane_iff]
    simp only [u, interp, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rcases hB.eq_or_lt with h2 | h2
    · left
      have h3 : weight d t ≠ 0 := fun h3 => by simp [← h2, h3] at h1
      rw [← h2, zero_mul, add_zero]
      exact mul_pos (hA.lt_of_ne' h3) hs₀
    · rcases eq_or_ne (sin (θ₁ - θ₀)) 0 with h3 | h3
      · left
        rw [(sin_eq_zero_iff_of_lt_of_lt (neg_lt_of_abs_lt hθ) (lt_of_abs_lt hθ)).1 h3, cos_zero,
          mul_one]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hA hs₀.le) (mul_pos h2 hs₁)
      · exact .inr (mul_ne_zero h2.ne' (mul_ne_zero hs₁.ne' h3))
  refine isCurveLength_of_interp hd h (ρ := fun t => ‖u t‖) (θ := fun t => θ₀ + Complex.arg (u t))
    (fun t ht => (hu.contDiffAt.norm ℝ (Complex.slitPlane_ne_zero (hslit t ht))).contDiffWithinAt)
    (fun t ht => ?_) (fun t _ => norm_nonneg _) ?_ ?_ fun t ht => ?_
  · have h1 := Complex.imCLM.contDiff.contDiffAt.comp t
      (((Complex.contDiffAt_log (n := 1) (hslit t ht)).restrict_scalars ℝ).comp t hu.contDiffAt)
    simp only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] at h1
    exact (contDiffAt_const.add h1).contDiffWithinAt
  · simp only [u]
    rw [interp_zero hd, Complex.arg_ofReal_of_nonneg hs₀.le, add_zero]
  · simp only [u]
    rw [interp_one hd, Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hs₁
      ⟨neg_lt_of_abs_lt hθ, (lt_of_abs_lt hθ).le⟩, add_sub_cancel]
  · push_cast
    rw [add_mul, Complex.exp_add, mul_left_comm, Complex.norm_mul_exp_arg_mul_I]
    have h1 : Complex.exp (θ₁ * Complex.I) =
      Complex.exp (θ₀ * Complex.I) * Complex.exp ((θ₁ - θ₀ : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
    rw [h1]
    simp only [u, interp, Complex.real_smul]
    push_cast
    ring

/-- The constant curve. -/
theorem isCurveLength_self (hα : 0 < α) (p : ℂ × ℝ) : IsCurveLength α p p 0 := by
  obtain ⟨θ, hθ⟩ := exists_conePolar_eq hα p
  have := IsCurveLength.curve (α := α) (r := fun _ => ‖p.1‖) (θ := fun _ => θ) (ζ := fun _ => p.2)
    contDiffOn_const contDiffOn_const contDiffOn_const fun _ _ => norm_nonneg _
  simpa [speed, hθ] using this

/-- Two points of which one is on the axis are joined by a curve as long as their distance. -/
theorem isCurveLength_of_axis (hα : 0 < α) {p q : ℂ × ℝ} (h : p.1 = 0 ∨ q.1 = 0) :
    IsCurveLength α p q (rawDist α p q) := by
  rcases eq_or_ne p q with rfl | hne
  · rw [rawDist_self]
    exact isCurveLength_self hα p
  obtain ⟨θ, h1, h2⟩ : ∃ θ, conePolar α ‖p.1‖ θ p.2 = p ∧ conePolar α ‖q.1‖ θ q.2 = q := by
    rcases h with h | h
    · obtain ⟨θ, hθ⟩ := exists_conePolar_eq hα q
      exact ⟨θ, by ext <;> simp [conePolar, h], hθ⟩
    · obtain ⟨θ, hθ⟩ := exists_conePolar_eq hα p
      exact ⟨θ, hθ, by ext <;> simp [conePolar, h]⟩
  have h3 := isCurveLength_of_ray (α := α) ((rawDist_nonneg α p q).lt_of_ne'
    (mt (rawDist_eq_zero_iff hα).1 hne)) (norm_nonneg p.1) (norm_nonneg q.1) θ (ζ₀ := p.2)
    (ζ₁ := q.2) (by rw [cosh_rawDist]; rcases h with h | h <;> simp [coshDist, cylCosh, h])
  rwa [h1, h2] at h3

/-- Two points are joined by a curve as long as their distance. -/
theorem isCurveLength_rawDist (hα : 0 < α) (p q : ℂ × ℝ) : IsCurveLength α p q (rawDist α p q) := by
  by_cases h : p.1 = 0 ∨ q.1 = 0
  · exact isCurveLength_of_axis hα h
  rcases eq_or_ne p q with rfl | hne
  · rw [rawDist_self]
    exact isCurveLength_self hα p
  rw [not_or] at h
  have hp := norm_pos_iff.2 h.1
  have hq := norm_pos_iff.2 h.2
  have hd := (rawDist_nonneg α p q).lt_of_ne' (mt (rawDist_eq_zero_iff hα).1 hne)
  obtain ⟨θ₀, h0⟩ := exists_conePolar_eq hα p
  obtain ⟨θ₁, h1, h2⟩ : ∃ θ₁, conePolar α ‖q.1‖ θ₁ q.2 = q ∧ |θ₀ - θ₁| ≤ α / 2 := by
    obtain ⟨θ₁, h1⟩ := exists_conePolar_eq hα q
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le hα θ₁ θ₀
    have hper : Function.Periodic (fun θ => conePolar α ‖q.1‖ θ q.2) α :=
      fun θ => conePolar_add hα.ne' _ θ _
    exact ⟨θ₁ + k * α, (hper.int_mul k θ₁).trans h1, by rwa [abs_sub_comm]⟩
  have h3 : angle α p.1 q.1 = min |θ₀ - θ₁| π := by
    have := angle_conePolar_eq_gap hα hp hq h2 p.2 q.2
    rwa [h0, h1] at this
  rcases lt_or_ge |θ₀ - θ₁| π with h4 | h4
  · rw [min_eq_left h4.le] at h3
    have h5 := isCurveLength_of_abs_lt (α := α) hd hp hq (by rwa [abs_sub_comm])
      (show cylCosh (p.2 - q.2) ‖p.1‖ ‖q.1‖ (θ₀ - θ₁) = _ by
        rw [cosh_rawDist, coshDist, h3, cylCosh, cylCosh, cos_abs])
    rwa [h0, h1] at h5
  · rw [min_eq_right h4] at h3
    obtain ⟨z, hz⟩ := exists_axis_between hd h3
    rw [← hz]
    exact (isCurveLength_of_axis hα (.inr rfl)).trans (isCurveLength_of_axis hα (.inl rfl))

/-- **The distance of the model cone comes from its metric**: `IsConeManifold.coneDist α p q` is
the least length of a piecewise `C¹` curve from `p` to `q`, in the metric
`dr² + sinh² r dθ² + cosh² r dζ²` with `θ` modulo `α`. -/
theorem isLeast_coneDist (hα : 0 < α) (p q : ℂ × ℝ) :
    IsLeast {ℓ | IsCurveLength α p q ℓ} (IsConeManifold.coneDist α p q) :=
  ⟨isCurveLength_rawDist hα p q, fun _ h => rawDist_le_of_isCurveLength hα h⟩

end Hyperbolic.ConeModel
