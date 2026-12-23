import Canon.Lemmas.KnotResurgence.LateralSums
import Canon.Lemmas.KnotResurgence.RayIntegral

/-!
# The Borel sums of a sector

The Laplace integrals of a function of exponential type in a sector, along the rays of the sector,
are the values of one analytic function.

## Main results

* `PowerSeries.exists_sectorSum`: the analytic function of a sector.
-/

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace PowerSeries

/-- On an arc shorter than a half circle the real part of `e^{iψ} z` is at least the smaller of its
values at the ends, if these are not negative. -/
theorem min_le_re_exp_mul {φ φ' ψ : ℝ} {z : ℂ} (h : φ' - φ < π) (hψ : ψ ∈ Icc φ φ')
    (h1 : 0 ≤ (Circle.exp φ * z).re) (h2 : 0 ≤ (Circle.exp φ' * z).re) :
    min (Circle.exp φ * z).re (Circle.exp φ' * z).re ≤ (Circle.exp ψ * z).re := by
  have hre (θ : ℝ) : (Circle.exp θ * z).re = Real.cos θ * z.re - Real.sin θ * z.im := by
    rw [mul_re, LogLaplace.re_circle, LogLaplace.im_circle]
  obtain hφ | hφ := hψ.1.eq_or_lt
  · rw [hφ]
    exact min_le_left _ _
  have hs : 0 < Real.sin (φ' - φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hψ.2]) h
  have ha : 0 ≤ Real.sin (φ' - ψ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.2]) (by linarith)
  have hb : 0 ≤ Real.sin (ψ - φ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hψ.2])
  have hsum : Real.sin (φ' - φ) ≤ Real.sin (φ' - ψ) + Real.sin (ψ - φ) := by
    rw [show φ' - φ = φ' - ψ + (ψ - φ) by ring, Real.sin_add]
    nlinarith [Real.cos_le_one (ψ - φ), Real.cos_le_one (φ' - ψ)]
  have hlin : Real.sin (φ' - φ) * (Circle.exp ψ * z).re =
      Real.sin (φ' - ψ) * (Circle.exp φ * z).re + Real.sin (ψ - φ) * (Circle.exp φ' * z).re := by
    simp only [hre, Real.sin_sub]
    ring
  have hm := min_le_left (Circle.exp φ * z).re (Circle.exp φ' * z).re
  have hm' := min_le_right (Circle.exp φ * z).re (Circle.exp φ' * z).re
  have hm0 := le_min h1 h2
  refine le_of_mul_le_mul_left ?_ hs
  nlinarith

section Ray

variable {g : ℂ → ℂ} {A C φ : ℝ} {τ : ℂ}

theorem norm_integrand_le
    (hg : ∀ t : ℝ, 0 ≤ t → ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t)) (w : ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖w * cexp (-(t * w)) * g (t * Circle.exp φ)‖ ≤ ‖w‖ * (C * Real.exp (-((w.re - A) * t))) := by
  rw [mul_assoc, norm_mul, norm_mul, norm_exp, neg_re, re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hg t ht)
    (Real.exp_pos _).le).trans (le_of_eq ?_)) (norm_nonneg w)
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

theorem integrableOn_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0

/-- The Laplace integral along a ray is the limit of the integrals over finite intervals. -/
theorem tendsto_rayIntegral (ha : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g (t * Circle.exp φ))
    (hg : ∀ t : ℝ, 0 ≤ t → ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))
    (hτ : A < (Circle.exp φ * τ⁻¹).re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
      (Circle.exp φ / τ : ℂ) * cexp (-(t * (Circle.exp φ / τ))) * g (t * Circle.exp φ)) atTop
      (𝓝 (rayIntegral g (Circle.exp φ) τ)) := by
  rw [← div_eq_mul_inv] at hτ
  refine intervalIntegral_tendsto_integral_Ioi 0 (Integrable.mono'
    (((integrableOn_exp_neg_mul (sub_pos.2 hτ)).const_mul C).const_mul
      ‖(Circle.exp φ / τ : ℂ)‖) ?_ ?_) tendsto_id
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    refine (ContinuousAt.mul (by fun_prop) ?_).continuousWithinAt
    exact ContinuousAt.comp_of_eq (ha t (le_of_lt ht)).continuousAt (by fun_prop) rfl
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht =>
      norm_integrand_le hg _ (le_of_lt ht))

/-- The Laplace integral along a ray is holomorphic where it converges. -/
theorem differentiableAt_rayIntegral_of_norm_le
    (ha : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g (t * Circle.exp φ))
    (hg : ∀ t : ℝ, 0 ≤ t → ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t)) (hτ0 : τ ≠ 0)
    (hτ : A < (Circle.exp φ * τ⁻¹).re) :
    DifferentiableAt ℂ (rayIntegral g (Circle.exp φ)) τ := by
  rw [← div_eq_mul_inv] at hτ
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg 0 le_rfl)) (Real.exp_pos _)
  obtain ⟨c, hc, hc'⟩ := exists_between hτ
  have hd : ContinuousAt (fun z : ℂ => (Circle.exp φ / z : ℂ)) τ := by fun_prop (disch := exact hτ0)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    ((((continuous_re.continuousAt.comp hd).eventually (lt_mem_nhds hc')).and
      (hd.norm.eventually (gt_mem_nhds (lt_add_one _)))).and (eventually_ne_nhds hτ0))
  have he (z : ℂ) : rayIntegral g (Circle.exp φ) z = ∫ t in Ioi (0 : ℝ), (Circle.exp φ / z : ℂ) *
      cexp (-((|t| : ℝ) * (Circle.exp φ / z))) * g ((|t| : ℝ) * Circle.exp φ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [abs_of_pos (mem_Ioi.1 ht)]
  rw [funext he]
  refine AndersenKashaev.differentiableAt_integral_of_dominated hr (bound := fun t =>
    (‖(Circle.exp φ / τ : ℂ)‖ + 1) * (C * Real.exp (-((c - A) * |t|)))) (fun z hz => ?_) ?_
    fun t z hz => ⟨?_, ?_⟩
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun t => ?_)
    refine ContinuousAt.mul (by fun_prop) ?_
    exact ContinuousAt.comp_of_eq (ha |t| (abs_nonneg t)).continuousAt (by fun_prop) rfl
  · refine (((integrableOn_exp_neg_mul (sub_pos.2 hc)).const_mul C).const_mul
      (‖(Circle.exp φ / τ : ℂ)‖ + 1)).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
    simp only [abs_of_pos (mem_Ioi.1 ht)]
  · have hz0 := (h z hz).2
    fun_prop (disch := exact hz0)
  · obtain ⟨⟨h1, h2⟩, -⟩ := h z hz
    refine (norm_integrand_le hg _ (abs_nonneg t)).trans (mul_le_mul h2.le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right (sub_le_sub_right h1.le A) (abs_nonneg t)))) hC)
      (by positivity) (by positivity))

/-- The Laplace integral along a ray is the Borel sum along it. -/
theorem hasBorelSumAlong_rayIntegral_of_norm_le {f : PowerSeries ℂ}
    (hf : HasFPowerSeriesAt g (borelSeries f) 0) (hτ0 : τ ≠ 0)
    (ha : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℂ g (t * Circle.exp φ))
    (hg : ∀ t : ℝ, 0 ≤ t → ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))
    (hτ : A < (Circle.exp φ * τ⁻¹).re) :
    HasBorelSumAlong f τ (φ - τ.arg) (rayIntegral g (Circle.exp φ) τ) := by
  have hdir (t : ℝ) :
      (t * Circle.exp (φ - τ.arg) * τ : ℂ) = ((t * ‖τ‖ : ℝ) : ℂ) * Circle.exp φ := by
    rw [mul_assoc, LogLaplace.circle_sub_arg_mul]
    push_cast
    ring
  have hτ' : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  refine ⟨g, hf, fun t ht => ?_, ?_⟩
  · rw [hdir]
    exact ha _ (mul_nonneg ht hτ'.le)
  refine ((tendsto_rayIntegral ha hg hτ).comp (tendsto_id.atTop_mul_const hτ')).congr fun R => ?_
  have hu : (Circle.exp (φ - τ.arg) : ℂ) = ‖τ‖ * (Circle.exp φ / τ) := by
    rw [← mul_div_assoc, ← LogLaplace.circle_sub_arg_mul, mul_div_cancel_right₀ _ hτ0]
  have h1 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := R) (fun t : ℝ =>
    (Circle.exp φ / τ : ℂ) * cexp (-(t * (Circle.exp φ / τ))) * g (t * Circle.exp φ)) ‖τ‖
  rw [zero_mul] at h1
  simp only [Function.comp_apply, id]
  rw [← h1, real_smul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h2 : (t : ℂ) * Circle.exp (φ - τ.arg) = ((t * ‖τ‖ : ℝ) : ℂ) * (Circle.exp φ / τ) := by
    rw [hu]
    push_cast
    ring
  rw [hdir, h2, hu]
  ring

end Ray

section Sector

variable {f : PowerSeries ℂ} {g : ℂ → ℂ} {A a b : ℝ}

/-- In a sector of at most a half turn the integrals along all rays on which they converge agree. -/
theorem rayIntegral_eq_of_mem_Ioo (hA0 : 0 ≤ A) (hab : b - a ≤ π) (h0 : ContinuousAt g 0)
    (hA : ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
      AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))
    {φ φ' : ℝ} (hφ : φ ∈ Ioo a b) (hφ' : φ' ∈ Ioo a b) {τ : ℂ} (hτ : A < (Circle.exp φ * τ⁻¹).re)
    (hτ' : A < (Circle.exp φ' * τ⁻¹).re) :
    rayIntegral g (Circle.exp φ) τ = rayIntegral g (Circle.exp φ') τ := by
  wlog hle : φ ≤ φ' generalizing φ φ'
  · exact (this hφ' hφ hτ' hτ (le_of_not_ge hle)).symm
  have hcont : Continuous fun θ : ℝ => ((Circle.exp θ : ℂ) * τ⁻¹).re := by fun_prop
  -- a slightly larger sector
  obtain ⟨α, hα, hα'⟩ := (((hcont.tendsto φ).eventually (lt_mem_nhds hτ)).filter_mono
    nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsLT hφ.1)).exists
  obtain ⟨β, hβ, hβ'⟩ := (((hcont.tendsto φ').eventually (lt_mem_nhds hτ')).filter_mono
    nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT hφ'.2)).exists
  have hαβ : β - α < π := by linarith [hα'.1, hβ'.2]
  set m := min (Circle.exp α * τ⁻¹ : ℂ).re (Circle.exp β * τ⁻¹ : ℂ).re with hm
  have hmA : A < m := lt_min hα hβ
  obtain ⟨s, hs⟩ := exists_forall_tendsto_integral_ray (a := α) (b := β)
    (K := fun ζ => τ⁻¹ * cexp (-(ζ * τ⁻¹)) * g ζ) (by linarith [hα'.2, hβ'.1]) (fun ψ hψ t ht => by
      obtain ⟨C, hC⟩ := hA ψ ψ (hα'.1.trans hψ.1) (hψ.2.trans hβ'.2)
      exact DifferentiableAt.mul (by fun_prop) (hC ψ ⟨le_rfl, le_rfl⟩ t ht.le).1.differentiableAt)
    (ContinuousAt.mul (by fun_prop) h0) (c := m - A) (sub_pos.2 hmA) fun a' b' ha' hb' => by
      obtain ⟨C, hC⟩ := hA a' b' (hα'.1.trans ha') (hb'.trans hβ'.2)
      refine ⟨‖τ⁻¹‖ * C, fun ψ hψ t ht => ?_⟩
      have hψm : m ≤ (Circle.exp ψ * τ⁻¹ : ℂ).re := min_le_re_exp_mul hαβ
        ⟨ha'.le.trans hψ.1, hψ.2.trans hb'.le⟩ (hA0.trans hα.le) (hA0.trans hβ.le)
      have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
        ((norm_nonneg _).trans (hC ψ hψ t ht).2) (Real.exp_pos _)
      have h1 := norm_integrand_le (fun t ht => (hC ψ hψ t ht).2) (Circle.exp ψ * τ⁻¹) ht
      rw [norm_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul, ← norm_mul, ← norm_mul,
        ← mul_assoc] at h1
      rw [mul_assoc ‖τ⁻¹‖]
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ ht))) hC0) (norm_nonneg _))
      linarith
  have hlim (ψ : ℝ) (hψ : ψ ∈ Ioo a b) (hψ' : ψ ∈ Ioo α β) (h : A < (Circle.exp ψ * τ⁻¹ : ℂ).re) :
      rayIntegral g (Circle.exp ψ) τ = s := by
    obtain ⟨C, hC⟩ := hA ψ ψ hψ.1 hψ.2
    refine tendsto_nhds_unique (tendsto_rayIntegral (fun t ht => (hC ψ ⟨le_rfl, le_rfl⟩ t ht).1)
      (fun t ht => (hC ψ ⟨le_rfl, le_rfl⟩ t ht).2) h) ((hs ψ hψ').congr fun R => ?_)
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [div_eq_mul_inv, mul_assoc]
  rw [hlim φ hφ ⟨hα'.2, hle.trans_lt hβ'.1⟩ hτ, hlim φ' hφ' ⟨hα'.2.trans_le hle, hβ'.1⟩ hτ']

/-- **The Borel sums of a sector** of at most a half turn, in which the Borel transform has
exponential type at most `A`, are the values of one analytic function, on all the half-planes
`Re (e^{iφ} / τ) > A` of the directions `φ` of the sector. -/
theorem exists_sectorSum (hA0 : 0 ≤ A) (hab : b - a ≤ π)
    (hg : HasFPowerSeriesAt g (borelSeries f) 0)
    (hA : ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
      AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t)) :
    ∃ s : ℂ → ℂ, ∀ φ ∈ Ioo a b, ∀ τ : ℂ, A < (Circle.exp φ * τ⁻¹).re →
      AnalyticAt ℂ s τ ∧ HasBorelSumAlong f τ (φ - τ.arg) (s τ) := by
  have key (τ : ℂ) (hτ : ∃ φ ∈ Ioo a b, A < (Circle.exp φ * τ⁻¹ : ℂ).re) := hτ
  choose! ψ hψ hψ' using key
  have hτ0 {φ : ℝ} {τ : ℂ} (hτ : A < (Circle.exp φ * τ⁻¹).re) : τ ≠ 0 := by
    rintro rfl
    rw [inv_zero, mul_zero, zero_re] at hτ
    exact hτ.not_ge hA0
  have heq {φ : ℝ} (hφ : φ ∈ Ioo a b) {τ : ℂ} (hτ : A < (Circle.exp φ * τ⁻¹).re) :
      rayIntegral g (Circle.exp (ψ τ)) τ = rayIntegral g (Circle.exp φ) τ :=
    rayIntegral_eq_of_mem_Ioo hA0 hab hg.analyticAt.continuousAt hA (hψ τ ⟨φ, hφ, hτ⟩) hφ
      (hψ' τ ⟨φ, hφ, hτ⟩) hτ
  refine ⟨fun τ => rayIntegral g (Circle.exp (ψ τ)) τ, fun φ hφ τ hτ => ?_⟩
  obtain ⟨C, hC⟩ := hA φ φ hφ.1 hφ.2
  have ha (t : ℝ) (ht : 0 ≤ t) := (hC φ ⟨le_rfl, le_rfl⟩ t ht).1
  have hC' (t : ℝ) (ht : 0 ≤ t) := (hC φ ⟨le_rfl, le_rfl⟩ t ht).2
  constructor
  · refine analyticAt_iff_eventually_differentiableAt.2 ?_
    have hd : ContinuousAt (fun w : ℂ => (Circle.exp φ * w⁻¹ : ℂ).re) τ :=
      continuous_re.continuousAt.comp (continuousAt_const.mul (continuousAt_inv₀ (hτ0 hτ)))
    have he := hd.eventually (lt_mem_nhds hτ)
    filter_upwards [he.eventually_nhds] with w hw
    refine (differentiableAt_rayIntegral_of_norm_le ha hC' (hτ0 hw.self_of_nhds)
      hw.self_of_nhds).congr_of_eventuallyEq (hw.mono fun z hz => heq hφ hz)
  · have h := hasBorelSumAlong_rayIntegral_of_norm_le hg (hτ0 hτ) ha hC' hτ
    rwa [← heq hφ hτ] at h

end Sector

end PowerSeries
