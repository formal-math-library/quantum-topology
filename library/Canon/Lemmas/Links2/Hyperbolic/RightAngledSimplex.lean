/-
The volume of a simplex of hyperbolic 3-space with three right dihedral angles.
-/
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.Published2.Hyperbolic.RightAngledSimplex

/-!
# The volume of a right-angled simplex

Over the ray from `0` in the direction `θ` the simplex `rightAngledSimplex α γ` extends to the
distance `cos γ / cos θ`, which makes the part of its volume over this ray
`¼ (2 log |2 sin (π/2 - θ)| - log |2 sin (γ + θ)| - log |2 sin (γ - θ)|)`.

## Main results

* `Published2.Hyperbolic.volume_rightAngledSimplex`: the volume of the simplex.
* `Published2.Hyperbolic.lobachevsky_combination_nonneg`: the formula for it is not negative.
-/

namespace Published2.Hyperbolic

open MeasureTheory Real Set
open _root_.Hyperbolic _root_.Hyperbolic.TetrahedronAux
open scoped ENNReal

variable {α γ : ℝ}

/-- The triangle over which the simplex lies, without the points of the unit circle. -/
private def base (α γ : ℝ) : Set ℂ :=
  {w | (0 ≤ w.re ∧ w.re ≤ cos γ) ∧ (0 ≤ w.im ∧ w.im ≤ w.re * tan α) ∧ Complex.normSq w < 1}

private theorem measurableSet_base : MeasurableSet (base α γ) := by
  refine ((measurableSet_le measurable_const Complex.measurable_re).inter
    (measurableSet_le Complex.measurable_re measurable_const)).inter
      (((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_le Complex.measurable_im (Complex.measurable_re.mul_const _))).inter
          (measurableSet_lt Complex.continuous_normSq.measurable measurable_const))

/-- The part of the volume of the simplex over the ray from `0` in the direction `θ`. -/
private noncomputable def density (γ θ : ℝ) : ℝ :=
  1 / 4 * (2 * log |2 * sin (π / 2 - θ)| - log |2 * sin (γ + θ)| - log |2 * sin (γ - θ)|)

private theorem intervalIntegrable_log_add (c a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => log |2 * sin (c + θ)|) volume a b := by
  have h := (intervalIntegrable_log_abs_two_mul_sin (c + a) (c + b)).comp_add_left c
  simpa using h

private theorem intervalIntegrable_log_sub (c a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => log |2 * sin (c - θ)|) volume a b := by
  have h := (intervalIntegrable_log_abs_two_mul_sin (c - a) (c - b)).comp_sub_left c
  simpa using h

private theorem intervalIntegrable_density (a b : ℝ) :
    IntervalIntegrable (density γ) volume a b :=
  ((((intervalIntegrable_log_sub (π / 2) a b).const_mul 2).sub
    (intervalIntegrable_log_add γ a b)).sub (intervalIntegrable_log_sub γ a b)).const_mul _

private theorem integral_density :
    ∫ θ in (0 : ℝ)..α, density γ θ = 1 / 4 * (lobachevsky (α + γ) + lobachevsky (α - γ) +
      2 * lobachevsky (π / 2 - α)) := by
  have h1 : ∫ θ in (0 : ℝ)..α, log |2 * sin (π / 2 - θ)| = lobachevsky (π / 2 - α) := by
    rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ => log |2 * sin θ|) (π / 2),
      integral_log_abs_two_mul_sin_eq_sub, sub_zero, lobachevsky_pi_div_two, sub_zero]
  have h2 : ∫ θ in (0 : ℝ)..α, log |2 * sin (γ + θ)| = lobachevsky γ - lobachevsky (α + γ) := by
    rw [intervalIntegral.integral_comp_add_left (fun θ : ℝ => log |2 * sin θ|) γ,
      integral_log_abs_two_mul_sin_eq_sub, add_zero, add_comm γ]
  have h3 : ∫ θ in (0 : ℝ)..α, log |2 * sin (γ - θ)| = -lobachevsky (α - γ) - lobachevsky γ := by
    rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ => log |2 * sin θ|) γ,
      integral_log_abs_two_mul_sin_eq_sub, sub_zero, ← lobachevsky_neg, neg_sub]
  simp only [density]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (((intervalIntegrable_log_sub (π / 2) 0 α).const_mul 2).sub
        (intervalIntegrable_log_add γ 0 α))
      (intervalIntegrable_log_sub γ 0 α), intervalIntegral.integral_sub
      ((intervalIntegrable_log_sub (π / 2) 0 α).const_mul 2) (intervalIntegrable_log_add γ 0 α),
    intervalIntegral.integral_const_mul, h1, h2, h3]
  ring

private theorem density_eq (hαγ : α ≤ γ) (hγ : γ < π / 2) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < α) :
    density γ θ = -(1 / 4) * log (1 - (cos γ / cos θ) ^ 2) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hp : 0 < sin (γ + θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hm : 0 < sin (γ - θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h : 1 - (cos γ / cos θ) ^ 2 =
      (2 * sin (γ + θ)) * (2 * sin (γ - θ)) / (2 * cos θ) ^ 2 := by
    rw [sin_add, sin_sub]
    field_simp
    linear_combination cos γ ^ 2 * sin_sq_add_cos_sq θ - cos θ ^ 2 * sin_sq_add_cos_sq γ
  rw [h, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    density, sin_pi_div_two_sub, abs_of_pos (by positivity), abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  push_cast
  ring

private theorem re_im_polar (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).re = r * cos θ ∧
      ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).im = r * sin θ := by
  constructor <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private theorem ratio_lt_one (hαγ : α ≤ γ) (hγ : γ < π / 2) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < α) :
    0 < cos γ / cos θ ∧ cos γ / cos θ < 1 := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hg : 0 < cos γ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact ⟨div_pos hg hc, (div_lt_one hc).2 (cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith)
    (by linarith))⟩

private theorem density_nonneg (hαγ : α ≤ γ) (hγ : γ < π / 2) {θ : ℝ} (hθ : θ ∈ Ioo 0 α) :
    0 ≤ density γ θ := by
  obtain ⟨h0, h1⟩ := ratio_lt_one hαγ hγ hθ.1 hθ.2
  rw [density_eq hαγ hγ hθ.1 hθ.2]
  have := log_nonpos (x := 1 - (cos γ / cos θ) ^ 2) (by nlinarith) (by nlinarith)
  linarith

/-- The combination of values of the Lobachevsky function that gives the volume of the simplex is
not negative. -/
theorem lobachevsky_combination_nonneg (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < π / 2) :
    0 ≤ 1 / 4 * (lobachevsky (α + γ) + lobachevsky (α - γ) + 2 * lobachevsky (π / 2 - α)) := by
  rw [← integral_density, intervalIntegral.integral_of_le hα.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun θ => density_nonneg hαγ hγ

private theorem polar_mem_base_iff (hαγ : α ≤ γ) (hγ : γ < π / 2) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < α) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∈ base α γ ↔ r ≤ cos γ / cos θ := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  obtain ⟨hx, hy⟩ := re_im_polar r θ
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    rw [hx] at h
    exact (le_div_iff₀ hc).2 h
  · intro h
    have hr1 : r < 1 := h.trans_lt (ratio_lt_one hαγ hγ h0 h1).2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hx]
      positivity
    · rw [hx]
      exact (le_div_iff₀ hc).1 h
    · rw [hy]
      positivity
    · have htan : tan θ ≤ tan α := (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith)
        h1).le
      rw [hx, hy, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hr.le
      calc sin θ = cos θ * tan θ := (mul_comm _ _).trans (tan_mul_cos hc.ne') |>.symm
        _ ≤ cos θ * tan α := mul_le_mul_of_nonneg_left htan hc.le
    · rw [normSq_polar]
      nlinarith

private theorem polar_notMem_base (hα : 0 < α) (hα' : α < π / 2) {θ : ℝ} (h0 : -π < θ) (h1 : θ < π)
    (h2 : θ ∉ Icc 0 α) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∉ base α γ := by
  obtain ⟨hx, hy⟩ := re_im_polar r θ
  rintro ⟨⟨h3, -⟩, ⟨h4, h5⟩, -⟩
  rw [hy] at h4 h5
  rw [hx] at h3 h5
  obtain h6 | h6 := lt_or_ge θ 0
  · have := sin_neg_of_neg_of_neg_pi_lt h6 h0
    nlinarith
  · have h7 : α < θ := not_le.1 fun h => h2 ⟨h6, h⟩
    have hca : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα'⟩
    have h8 := mul_le_mul_of_nonneg_right h5 hca.le
    rw [mul_assoc _ (tan α), tan_mul_cos hca.ne'] at h8
    have e : r * sin θ * cos α - r * cos θ * sin α = r * sin (θ - α) := by
      rw [sin_sub]
      ring
    have := mul_pos hr (sin_pos_of_pos_of_lt_pi (sub_pos.2 h7) (by linarith))
    linarith

private theorem lintegral_ray (hαγ : α ≤ γ) (hγ : γ < π / 2) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < α) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (base α γ).indicator
        (fun w : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq w))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      ENNReal.ofReal (density γ θ) := by
  obtain ⟨hR0, hR1⟩ := ratio_lt_one hαγ hγ h0 h1
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * (base α γ).indicator
        (fun w : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq w))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      (Ioc 0 (cos γ / cos θ)).indicator
        (fun r : ℝ => ENNReal.ofReal (r / (2 * (1 - r ^ 2)))) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases hrR : r ≤ cos γ / cos θ
    · rw [indicator_of_mem ((polar_mem_base_iff hαγ hγ h0 h1 hr0).2 hrR),
        indicator_of_mem (show r ∈ Ioc 0 _ from ⟨hr0, hrR⟩), normSq_polar,
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      ring
    · rw [indicator_of_notMem fun hm => hrR ((polar_mem_base_iff hαγ hγ h0 h1 hr0).1 hm),
        indicator_of_notMem fun hm : r ∈ Ioc 0 _ => hrR hm.2, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self, lintegral_Ioc_div_one_sub_sq hR0.le hR1,
    density_eq hαγ hγ h0 h1]

private theorem lintegral_base (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < π / 2) :
    ∫⁻ w in base α γ, ENNReal.ofReal (1 / (2 * (1 - Complex.normSq w))) =
      ENNReal.ofReal (1 / 4 * (lobachevsky (α + γ) + lobachevsky (α - γ) +
        2 * lobachevsky (π / 2 - α))) := by
  have hpi := Real.pi_pos
  set G : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq w))) with hG
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (measurable_const.div
    (measurable_const.mul (measurable_const.sub Complex.continuous_normSq.measurable)))
  have hFm : Measurable ((base α γ).indicator G) := hGm.indicator measurableSet_base
  have hsymm : Measurable fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ) := by
    have : (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
      funext p
      exact Complex.polarCoord_symm_apply p
    rw [this]
    fun_prop
  have hKm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • (base α γ).indicator G (Complex.polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hFm.comp hsymm)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [← lintegral_indicator measurableSet_base, ← Complex.lintegral_comp_polarCoord_symm,
    htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hKm.aemeasurable]
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)),
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • (base α γ).indicator G
        (Complex.polarCoord.symm (r, θ))) =
      (Ioo 0 α).indicator (fun θ => ENNReal.ofReal (density γ θ)) θ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume,
      (Set.countable_singleton α).ae_notMem volume] with θ hθ0 hθα hθ
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
    by_cases hm : θ ∈ Ioo 0 α
    · rw [indicator_of_mem hm, ← lintegral_ray hαγ hγ hm.1 hm.2]
    · rw [indicator_of_notMem hm]
      refine (setLIntegral_congr_fun (g := 0) measurableSet_Ioi fun r hr => ?_).trans lintegral_zero
      rw [indicator_of_notMem (polar_notMem_base hα (hαγ.trans_lt hγ) hθ.1 hθ.2 (fun hI => hm
        ⟨lt_of_le_of_ne hI.1 (Ne.symm hθ0), lt_of_le_of_ne hI.2 hθα⟩) hr), mul_zero]
      rfl
  have hint : IntegrableOn (density γ) (Ioo 0 α) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hα.le).1 (intervalIntegrable_density 0 α)
  rw [lintegral_congr_ae hae, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith)),
    ← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioo).2
      (Filter.Eventually.of_forall fun θ => density_nonneg hαγ hγ)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα.le, integral_density]

private theorem normSq_le_one (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < π / 2) {w : ℂ}
    (hx : 0 ≤ w.re ∧ w.re ≤ cos γ) (hy : 0 ≤ w.im ∧ w.im ≤ w.re * tan α) :
    Complex.normSq w ≤ 1 := by
  have hca : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hle : cos γ ≤ cos α := cos_le_cos_of_nonneg_of_le_pi hα.le (by linarith) hαγ
  have h1 : w.re * w.re ≤ cos α * cos α := mul_self_le_mul_self hx.1 (hx.2.trans hle)
  have h2 : w.im * w.im ≤ w.re * tan α * (w.re * tan α) := mul_self_le_mul_self hy.1 hy.2
  have h3 : 1 + tan α ^ 2 = (cos α ^ 2)⁻¹ := by
    rw [← inv_one_add_tan_sq hca.ne', inv_inv]
  rw [Complex.normSq_apply]
  calc w.re * w.re + w.im * w.im ≤ w.re * w.re * (1 + tan α ^ 2) := by linarith
    _ ≤ cos α * cos α * (cos α ^ 2)⁻¹ := by
      rw [h3]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 := by
      field_simp

/-- The volume of the simplex with three right dihedral angles and the dihedral angles `α`,
`π / 2 - α` and `γ`. -/
theorem volume_rightAngledSimplex (hα : 0 < α) (hαγ : α ≤ γ) (hγ : γ < π / 2) :
    volume (rightAngledSimplex α γ) =
      ENNReal.ofReal (1 / 4 * (lobachevsky (α + γ) + lobachevsky (α - γ) +
        2 * lobachevsky (π / 2 - α))) := by
  set f : ℂ → ℝ := fun w => √(1 - Complex.normSq w)
  have hf : Measurable f := (measurable_const.sub Complex.continuous_normSq.measurable).sqrt
  have hnull : volume (Metric.sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere volume (0 : ℂ) 1
  have hsub1 : {p : UpperHalfSpace | p.z ∈ base α γ ∧ f p.z ≤ p.t} ⊆ rightAngledSimplex α γ := by
    rintro p ⟨hz, ht⟩
    have := (Real.sqrt_le_left p.t_pos.le).1 ht
    exact ⟨hz.1, hz.2.1, by linarith⟩
  have hsub2 : rightAngledSimplex α γ ⊆ {p : UpperHalfSpace | p.z ∈ base α γ ∧ f p.z ≤ p.t} ∪
      {p : UpperHalfSpace | p.z ∈ Metric.sphere (0 : ℂ) 1} := by
    rintro p ⟨hx, hy, ht⟩
    obtain h | h := (normSq_le_one hα hαγ hγ hx hy).lt_or_eq
    · exact .inl ⟨⟨hx, hy, h⟩, (Real.sqrt_le_left p.t_pos.le).2 (by linarith)⟩
    · refine .inr ?_
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm, Complex.norm_def, h, Real.sqrt_one]
  have hvol : volume (rightAngledSimplex α γ) =
      volume {p : UpperHalfSpace | p.z ∈ base α γ ∧ f p.z ≤ p.t} := by
    refine le_antisymm ?_ (measure_mono hsub1)
    refine (measure_mono hsub2).trans ((measure_union_le _ _).trans ?_)
    rw [UpperHalfSpace.volume_setOf_z_mem_eq_zero hnull, add_zero]
  rw [hvol, UpperHalfSpace.volume_setOf_mem_and_le measurableSet_base hf
    fun w hw => Real.sqrt_pos.2 (sub_pos.2 hw.2.2), ← lintegral_base hα hαγ hγ]
  refine setLIntegral_congr_fun measurableSet_base fun w hw => ?_
  rw [Real.sq_sqrt (sub_nonneg.2 hw.2.2.le)]

end Published2.Hyperbolic
