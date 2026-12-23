/-
Divergent integrals on a spectral curve on the sphere.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Series

/-!
# The integrals of the forms of the curve `u = i arctan s²`, `v = -2i arctan s`

From a ramification point they diverge, and they have no finite part in the coordinate `u - u(o)`,
of which the local coordinate is the square root.

## Main results

* `FurtherTheory.HasPolarPart.eq_zero_of_odd`: integrals with a polar part of odd order.
* `FurtherTheory.ArctanCurve.coeff_one_chainSeries_eq_zero`,
  `FurtherTheory.ArctanCurve.coeff_one_finitePartSeries_sq_eq_zero`: the first coefficients of the
  series of such integrals.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold OnePoint Real

namespace FurtherTheory

variable {z f : ℝ → ℂ} {P : Polynomial ℂ}

/-- If the polar part has a term of odd order, the integral diverges, and it has no finite part in
the square of the coordinate. -/
theorem HasPolarPart.eq_zero_of_odd (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) (h : HasPolarPart z f P)
    {k : ℕ} (hk : Odd k) (hP : P.coeff k ≠ 0) :
    ∫ t in (0 : ℝ)..1, f t = 0 ∧ finitePart (fun s => z s ^ 2) f = 0 := by
  refine ⟨intervalIntegral.integral_undef fun hf => hP ?_, dif_neg fun ⟨c, hc⟩ => hP ?_⟩
  · have h1 : HasPolarPart z f (Polynomial.C (∫ t in (0 : ℝ)..1, f t)) := by
      have h2 := (tendsto_integral hf).sub_const (∫ t in (0 : ℝ)..1, f t)
      rw [sub_self] at h2
      exact h2.congr fun s => by rw [Polynomial.eval_C]
    rw [h.unique hz h1, Polynomial.coeff_C, if_neg hk.pos.ne']
  · obtain ⟨Q, -, hQ⟩ := hc.exists_hasPolarPart
    have h1 : HasPolarPart z f (Polynomial.expand ℂ 2 Q) :=
      Tendsto.congr (fun s => by rw [Polynomial.expand_eval, inv_pow]) hQ
    rw [h.unique hz h1, Polynomial.coeff_expand two_pos, if_neg fun h2 =>
      Nat.not_even_iff_odd.2 hk (even_iff_two_dvd.2 h2)]

namespace ArctanCurve

/-- The polar part of the integral of a combination of powers of the parameter. -/
theorem hasPolarPart_powers {p : ℝ} (hp : 0 < p) (a b c d : ℂ)
    (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t = a / t ^ 4 + b / t ^ 2 + c + d * t ^ 2) :
    HasPolarPart (coordinate p) f
      (Polynomial.C (a / 3 * (p * Complex.exp (π / 4 * Complex.I)) ^ 3) * Polynomial.X ^ 3 +
        Polynomial.C (b * (p * Complex.exp (π / 4 * Complex.I))) * Polynomial.X +
          Polynomial.C (c + d / 3 - a / 3 - b)) := by
  have h1 := (tendsto_inv_pow_sub hp (k := 3) (Or.inr rfl)).const_mul (a / 3)
  have h2 := (tendsto_inv_pow_sub hp (k := 1) (Or.inl rfl)).const_mul b
  have h3 : Tendsto (fun s : ℝ => c * (s : ℂ) + d / 3 * (s : ℂ) ^ 3) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have h4 := (h1.add h2).sub h3
  simp only [mul_zero, add_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have hne : ∀ t ∈ uIcc s 1, (t : ℂ) ≠ 0 := fun t ht => by
    rw [uIcc_of_le hs.2.le] at ht
    exact_mod_cast (hs.1.trans_le ht.1).ne'
  have h5 : ∀ t ∈ uIcc s 1, HasDerivAt
      (fun t : ℝ => -(a / 3) * ((t : ℂ) ^ 3)⁻¹ - b * (t : ℂ)⁻¹ + c * t + d / 3 * (t : ℂ) ^ 3)
      (a / t ^ 4 + b / t ^ 2 + c + d * t ^ 2) t := fun t ht => by
    have h6 := (((((hasDerivAt_pow 3 (t : ℂ)).fun_inv (pow_ne_zero 3 (hne t ht))).const_mul
      (-(a / 3))).sub ((hasDerivAt_inv (hne t ht)).const_mul b)).add
        ((hasDerivAt_id (t : ℂ)).const_mul c)).add ((hasDerivAt_pow 3 (t : ℂ)).const_mul (d / 3))
    refine h6.comp_ofReal.congr_deriv ?_
    have := hne t ht
    field_simp
    norm_num
    ring
  have h6 : ContinuousOn (fun t : ℝ => a / (t : ℂ) ^ 4 + b / t ^ 2 + c + d * t ^ 2) (uIcc s 1) :=
    (((continuousOn_const.div (by fun_prop) fun t ht => pow_ne_zero 4 (hne t ht)).add
      (continuousOn_const.div (by fun_prop) fun t ht => pow_ne_zero 2 (hne t ht))).add
        continuousOn_const).add (by fun_prop)
  rw [intervalIntegral.integral_congr fun t ht => hf t ?_,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h5 h6.intervalIntegrable]
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    generalize (coordinate p s)⁻¹ = y
    have := hne s left_mem_uIcc
    push_cast
    field_simp
    ring
  · rw [uIcc_of_le hs.2.le] at ht
    exact ⟨hs.1.trans_le ht.1, ht.2⟩

/-- Such an integral diverges if there is a negative power, and it has no finite part in the square
of the coordinate. -/
theorem eq_zero_of_powers {p : ℝ} (hp : 0 < p) {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) (c d : ℂ)
    (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t = a / t ^ 4 + b / t ^ 2 + c + d * t ^ 2) :
    ∫ t in (0 : ℝ)..1, f t = 0 ∧ finitePart (fun s => coordinate p s ^ 2) f = 0 := by
  have hq : (p : ℂ) * Complex.exp (π / 4 * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hp.ne') (Complex.exp_ne_zero _)
  have h1 := hasPolarPart_powers hp a b c d hf
  generalize (p : ℂ) * Complex.exp (π / 4 * Complex.I) = q at hq h1
  have h2 : ∀ k : ℕ, k = 1 ∨ k = 3 → (Polynomial.C (a / 3 * q ^ 3) * Polynomial.X ^ 3 +
      Polynomial.C (b * q) * Polynomial.X + Polynomial.C (c + d / 3 - a / 3 - b)).coeff k =
        if k = 1 then b * q else a / 3 * q ^ 3 := fun k hk => by
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases hk with rfl | rfl <;> simp
  rcases hab with h | h
  · refine h1.eq_zero_of_odd (tendsto_coordinate hp) (k := 3) (by decide) ?_
    rw [h2 3 (Or.inr rfl)]
    simp [h, hq]
  · refine h1.eq_zero_of_odd (tendsto_coordinate hp) (k := 1) (by decide) ?_
    rw [h2 1 (Or.inl rfl)]
    simp [h, hq]

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A form with the coefficient `a / s² + b` along the path or its image. -/
theorem formAlong_eq {p : ℝ} (hp : 0 < p) {φ : OnePoint ℂ → ℂ} {a b : ℂ}
    (hφ : ∀ s : ℂ, s ≠ 0 → φ s = a / s ^ 2 + b) (j : Fin 2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    formAlong φ (![path p, sphereInv ∘ path p] j) t =
      0 / t ^ 4 + ![a / p, -b / p] j / t ^ 2 + ![b * p, -a * p] j + 0 * t ^ 2 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  fin_cases j
  · show formAlong φ (path p) t = 0 / t ^ 4 + a / p / t ^ 2 + b * p + 0 * t ^ 2
    rw [formAlong_path, Complex.ofReal_mul, hφ _ (mul_ne_zero hp0 ht0)]
    field_simp
    ring
  · show formAlong φ (sphereInv ∘ path p) t = 0 / t ^ 4 + -b / p / t ^ 2 + -a * p + 0 * t ^ 2
    rw [formAlong_inv_path _ hp.ne' ht.1.ne', Complex.ofReal_inv, Complex.ofReal_mul,
      hφ _ (inv_ne_zero (mul_ne_zero hp0 ht0))]
    push_cast
    field_simp
    ring

/-- If divergent integrals are given the value zero, then the integrals of `ω^0_3` are zero. -/
theorem form_zero_three_eq_zero {p : ℝ} (hp : 0 < p) {J : (ℝ → ℂ) → ℂ}
    (h0 : ∀ f : ℝ → ℂ, (∀ t ∈ Ioc (0 : ℝ) 1, f t = 0) → J f = 0)
    (hJ : ∀ (f : ℝ → ℂ) (a b c d : ℂ), a ≠ 0 ∨ b ≠ 0 →
      (∀ t ∈ Ioc (0 : ℝ) 1, f t = a / t ^ 4 + b / t ^ 2 + c + d * t ^ 2) → J f = 0)
    (i j k : Fin 2) :
    J (formAlong (fun q => J (formAlong (fun q' => J (formAlong (fun q'' => curve.form 0 3
      (Fin.cons q (Fin.cons q' (Fin.cons q'' Fin.elim0)))) (![path p, sphereInv ∘ path p] k)))
        (![path p, sphereInv ∘ path p] j))) (![path p, sphereInv ∘ path p] i)) = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine h0 _ fun t ht => mul_eq_zero_of_left (h0 _ fun t' ht' => mul_eq_zero_of_left ?_ _) _
  obtain ⟨s, hs, hst⟩ := exists_coe_eq hp (mem_image_of_mem _ ht)
  obtain ⟨s', hs', hst'⟩ := exists_coe_eq hp (mem_image_of_mem _ ht')
  rw [← hst, ← hst']
  refine hJ _ _ _ _ _ (Or.inr ?_) fun t ht =>
    formAlong_eq hp (a := (s ^ 2 * s' ^ 2)⁻¹ / 4) (b := -1 / 4) (fun s'' hs'' => ?_) k ht
  · fin_cases k
    · simp [hs, hs', hp0]
    · simp [hp0]
  · refine (congrArg (curve.form 0 3) (funext fun i => ?_)).trans
      ((form_zero_three (s := ![s, s', s'']) fun i => by fin_cases i <;> assumption).trans ?_)
    · fin_cases i <;> rfl
    · rw [Fin.prod_univ_three]
      show ((s ^ 2)⁻¹ * (s' ^ 2)⁻¹ * (s'' ^ 2)⁻¹ - 1) / 4 = _
      field_simp
      ring

/-- So are the integrals of `ω^1_1`. -/
theorem form_one_one_eq_zero {p : ℝ} (hp : 0 < p) {J : (ℝ → ℂ) → ℂ}
    (hJ : ∀ (f : ℝ → ℂ) (a b c d : ℂ), a ≠ 0 ∨ b ≠ 0 →
      (∀ t ∈ Ioc (0 : ℝ) 1, f t = a / t ^ 4 + b / t ^ 2 + c + d * t ^ 2) → J f = 0) (j : Fin 2) :
    J (formAlong (fun q => curve.form 1 1 fun _ => q) (![path p, sphereInv ∘ path p] j)) = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine hJ _ (1 / (32 * p ^ 3)) (1 / (96 * p)) (-p / 96) (-p ^ 3 / 32) (Or.inl (by simp [hp0]))
    fun t ht => ?_
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  fin_cases j
  · show formAlong _ (path p) t = _
    rw [formAlong_path, Complex.ofReal_mul, form_one_one (mul_ne_zero hp0 ht0)]
    field_simp
    ring
  · show formAlong _ (sphereInv ∘ path p) t = _
    rw [formAlong_inv_path _ hp.ne' ht.1.ne', Complex.ofReal_inv, Complex.ofReal_mul,
      form_one_one (inv_ne_zero (mul_ne_zero hp0 ht0))]
    push_cast
    field_simp
    ring

/-- The integral of a function that is zero off `0`. -/
theorem integral_eq_zero {f : ℝ → ℂ} (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t = 0) :
    ∫ t in (0 : ℝ)..1, f t = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hf

/-- Without finite parts the first coefficient of the series is zero. -/
theorem coeff_one_chainSeries_eq_zero {p : ℝ} (hp : 0 < p) :
    PowerSeries.coeff 1 (chainSeries curve (fun _ => 1) ![path p, sphereInv ∘ path p]) = 0 := by
  have hJ (f : ℝ → ℂ) (a b c d : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
      (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t = a / t ^ 4 + b / t ^ 2 + c + d * t ^ 2) :
      ∫ t in (0 : ℝ)..1, f t = 0 := (eq_zero_of_powers hp hab c d hf).1
  have h1 (j : Fin 2) : integralAlong (fun q => curve.form 1 1 fun _ => q)
      (![path p, sphereInv ∘ path p] j) = 0 := form_one_one_eq_zero hp hJ j
  rw [coeff_one_chainSeries, Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _
    (form_zero_three_eq_zero hp (fun _ => integral_eq_zero) hJ (e 0) (e 1) (e 2)),
    Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (h1 j), zero_div, zero_add]

/-- With finite parts in the coordinate `u - u(o)` it is zero as well. -/
theorem coeff_one_finitePartSeries_sq_eq_zero {p : ℝ} (hp : 0 < p) :
    PowerSeries.coeff 1 (finitePartSeries curve (fun s => coordinate p s ^ 2) (fun _ => 1)
      ![path p, sphereInv ∘ path p]) = 0 := by
  have hJ (f : ℝ → ℂ) (a b c d : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
      (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t = a / t ^ 4 + b / t ^ 2 + c + d * t ^ 2) :
      finitePart (fun s => coordinate p s ^ 2) f = 0 := (eq_zero_of_powers hp hab c d hf).2
  have h0 (f : ℝ → ℂ) (hf : ∀ t ∈ Ioc (0 : ℝ) 1, f t = 0) :
      finitePart (fun s => coordinate p s ^ 2) f = 0 := by
    obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 (tendsto_coordinate hp)
    have h3 : Tendsto (fun s => coordinate p s ^ 2) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using h1.pow 2, h2.mono fun s hs => pow_ne_zero 2 hs⟩
    have h4 := hasFinitePart_of_intervalIntegrable (f := fun _ => 0) h3 intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h4
    exact (h4.congr fun t ht => (hf t ht).symm).finitePart_eq
  rw [coeff_one_finitePartSeries, Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _
    (form_zero_three_eq_zero hp h0 hJ (e 0) (e 1) (e 2)),
    Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (form_one_one_eq_zero hp hJ j), zero_div,
    zero_add]

end ArctanCurve

end FurtherTheory

end
