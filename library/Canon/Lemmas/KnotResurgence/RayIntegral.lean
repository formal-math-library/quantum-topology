/-
Laplace integrals along rays in a half-plane.
-/
import Canon.KnotResurgence.Stokes
import Canon.Lemmas.AndersenKashaev.Parameter
import Canon.Lemmas.KnotResurgence.LogLaplace

/-!
# Borel sums on horodiscs

Let the Borel transform of a series continue to a half-plane and grow at most exponentially there,
uniformly away from the boundary.  Then its Laplace integrals along the rays of the half-plane are
the values of one function, which is analytic on a disc that touches the boundary line at `0`.

## Main definitions

* `PowerSeries.rayIntegral`: the Laplace integral along a ray.

## Main results

* `PowerSeries.rayIntegral_congr`: the integrals along the rays of a half-plane agree.
* `PowerSeries.exists_horodiscSum`: the Borel sums continue to a horodisc.
* `PowerSeries.ContinuesSumsBelow.eqOn_horodisc`: in one way only.
-/

open Complex Filter MeasureTheory Set Metric
open scoped Real Topology

noncomputable section

namespace PowerSeries

/-- The points with `R < ± im (-1/τ)` form a disc that touches the real axis at `0`. -/
theorem lt_mul_im_iff {ε R : ℝ} (hR : 0 ≤ R) (τ : ℂ) :
    R < ε * (-1 / τ).im ↔ R * normSq τ < ε * τ.im := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp [hR]
  · rw [LogLaplace.im_neg_one_div, ← mul_div_assoc, lt_div_iff₀ (normSq_pos.2 hτ)]

theorem convex_horodisc {ε R : ℝ} (hR : 0 ≤ R) : Convex ℝ {τ : ℂ | R * normSq τ < ε * τ.im} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, normSq_apply] at hx hy ⊢
  have h1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have h2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [h1, h2]
  have h3 : R * ((a * x.re + b * y.re) * (a * x.re + b * y.re) +
      (a * x.im + b * y.im) * (a * x.im + b * y.im)) ≤
      a * (R * (x.re * x.re + x.im * x.im)) + b * (R * (y.re * y.re + y.im * y.im)) := by
    have h4 : 0 ≤ R * (a * b) * ((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) := by positivity
    obtain rfl : b = 1 - a := by linarith
    nlinarith
  refine h3.trans_lt ?_
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left hy.le hb]

theorem isOpen_horodisc (ε R : ℝ) : IsOpen {τ : ℂ | R * normSq τ < ε * τ.im} :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The **Laplace integral** of `g` at `τ` along the ray through `v`: the integral of
`exp (-ζ/τ) g(ζ) / τ`. -/
def rayIntegral (g : ℂ → ℂ) (v τ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), v / τ * cexp (-(t * (v / τ))) * g (t * v)

theorem rayIntegral_mul {l : ℝ} (hl : 0 < l) (g : ℂ → ℂ) (v τ : ℂ) :
    rayIntegral g (l * v) τ = rayIntegral g v τ := by
  have h := integral_comp_mul_left_Ioi'
    (fun t : ℝ => v / τ * cexp (-(t * (v / τ))) * g (t * v)) 0 hl
  rw [mul_zero] at h
  rw [rayIntegral, rayIntegral, ← h, ← integral_smul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [real_smul, ofReal_mul]
  rw [show (t : ℂ) * (l * v / τ) = l * t * (v / τ) by ring,
    show (t : ℂ) * (l * v) = l * t * v by ring]
  ring

section HalfPlane

variable {f : PowerSeries ℂ} {g : ℂ → ℂ} {A s : ℝ} (hA0 : 0 ≤ A)
  (hA : ∀ b : ℝ, ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ b * (s * z.re) →
    AnalyticAt ℂ g z ∧ ‖g z‖ ≤ C * Real.exp (A * ‖z‖))

include hA0 hA in
/-- Near a ray on which the Laplace integral converges the integrands have a common bound. -/
theorem exists_norm_rayIntegrand_le {v τ : ℂ} (h0 : 0 < s * v.re) (h1 : A * ‖v‖ < (v / τ).re) :
    ∃ K c : ℝ, 0 < c ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (v, τ), ∀ t : ℝ, 0 ≤ t →
      AnalyticAt ℂ g (t * p.1) ∧ p.2 ≠ 0 ∧
        ‖p.1 / p.2 * cexp (-(t * (p.1 / p.2))) * g (t * p.1)‖ ≤ K * Real.exp (-(c * t)) := by
  have hτ : τ ≠ 0 := by
    rintro rfl
    rw [div_zero, zero_re] at h1
    exact h1.not_ge (by positivity)
  obtain ⟨C, hC⟩ := hA ((|v.im| + 1) / (s * v.re / 2))
  obtain ⟨c, hc0, hc⟩ := exists_between (sub_pos.2 h1)
  refine ⟨(‖v / τ‖ + 1) * C, c, hc0, ?_⟩
  have hd : ContinuousAt (fun p : ℂ × ℂ => p.1 / p.2) (v, τ) :=
    continuousAt_fst.div continuousAt_snd hτ
  have e1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (v, τ), c < (p.1 / p.2).re - A * ‖p.1‖ :=
    continuousAt_const.eventually_lt ((continuous_re.continuousAt.comp hd).sub
      (continuousAt_const.mul continuousAt_fst.norm)) hc
  have e2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (v, τ), ‖p.1 / p.2‖ < ‖v / τ‖ + 1 :=
    hd.norm.eventually_lt continuousAt_const (lt_add_one _)
  have e3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (v, τ), s * v.re / 2 < s * p.1.re :=
    continuousAt_const.eventually_lt (by fun_prop) (half_lt_self h0)
  have e4 : ∀ᶠ p : ℂ × ℂ in 𝓝 (v, τ), |p.1.im| < |v.im| + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_add_one _)
  filter_upwards [e1, e2, e3, e4, continuousAt_snd.eventually_ne hτ] with p h1 h2 h3 h4 h5 t ht
  have h6 : |((t : ℂ) * p.1).im| ≤ (|v.im| + 1) / (s * v.re / 2) * (s * ((t : ℂ) * p.1).re) := by
    rw [im_ofReal_mul, re_ofReal_mul, abs_mul, abs_of_nonneg ht, mul_left_comm s, mul_left_comm _ t]
    refine mul_le_mul_of_nonneg_left (h4.le.trans ?_) ht
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos h0)]
    exact mul_le_mul_of_nonneg_left h3.le (by positivity)
  obtain ⟨h7, h8⟩ := hC _ h6
  refine ⟨h7, h5, ?_⟩
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h8) (Real.exp_pos _)
  rw [norm_mul, norm_mul, norm_exp, neg_re, re_ofReal_mul]
  calc ‖p.1 / p.2‖ * Real.exp (-(t * (p.1 / p.2).re)) * ‖g (t * p.1)‖
      ≤ (‖v / τ‖ + 1) * Real.exp (-(t * (p.1 / p.2).re)) *
          (C * Real.exp (A * ‖(t : ℂ) * p.1‖)) := by gcongr
    _ = (‖v / τ‖ + 1) * C * Real.exp (-(t * ((p.1 / p.2).re - A * ‖p.1‖))) := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht, show -(t * ((p.1 / p.2).re - A * ‖p.1‖)) =
          -(t * (p.1 / p.2).re) + A * (t * ‖p.1‖) by ring, Real.exp_add]
        ring
    _ ≤ (‖v / τ‖ + 1) * C * Real.exp (-(c * t)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h1.le ht

include hA0 hA in
/-- The Laplace integral is holomorphic in the ray and in the variable. -/
theorem differentiableAt_rayIntegral {V T : ℂ → ℂ} (hV : Differentiable ℂ V)
    (hT : Differentiable ℂ T) {z₀ : ℂ} (h0 : 0 < s * (V z₀).re)
    (h1 : A * ‖V z₀‖ < (V z₀ / T z₀).re) :
    DifferentiableAt ℂ (fun z => rayIntegral g (V z) (T z)) z₀ := by
  obtain ⟨K, c, hc, h⟩ := exists_norm_rayIntegrand_le hA0 hA h0 h1
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
    ((hV.continuous.prodMk hT.continuous).continuousAt.eventually h)
  have he (z : ℂ) : rayIntegral g (V z) (T z) = ∫ t in Ioi (0 : ℝ),
      V z / T z * cexp (-((|t| : ℝ) * (V z / T z))) * g ((|t| : ℝ) * V z) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      simp only [abs_of_pos (mem_Ioi.1 ht)]
  simp only [he]
  refine AndersenKashaev.differentiableAt_integral_of_dominated hr
    (bound := fun t => K * Real.exp (-(c * |t|))) (fun z hz => ?_) ?_ fun t z hz => ⟨?_, ?_⟩
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun t => ?_)
    have h2 := ((h z hz |t| (abs_nonneg t)).1).continuousAt
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.comp_of_eq h2 (by fun_prop) rfl)
  · have h2 := (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul K
    refine h2.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    simp only [abs_of_pos (mem_Ioi.1 ht), neg_mul]
  · obtain ⟨h2, h3, -⟩ := h z hz |t| (abs_nonneg t)
    have h4 : DifferentiableAt ℂ (fun z => V z / T z) z := (hV z).div (hT z) h3
    exact (h4.mul (h4.const_mul _).neg.cexp).mul
      (h2.differentiableAt.comp z ((hV z).const_mul _))
  · exact (h z hz |t| (abs_nonneg t)).2.2

include hA0 hA in
/-- The Laplace integrals along all rays of a half-plane on which they converge agree. -/
theorem rayIntegral_congr {v w τ : ℂ} (h0 : 0 < s * v.re) (h1 : A * ‖v‖ < (v / τ).re)
    (h0' : 0 < s * w.re) (h1' : A * ‖w‖ < (w / τ).re) :
    rayIntegral g v τ = rayIntegral g w τ := by
  set D : Set ℂ := {v | 0 < s * v.re ∧ A * ‖v‖ < (v / τ).re} with hD
  have ho : IsOpen D := .and (isOpen_lt continuous_const (by fun_prop))
    (isOpen_lt (by fun_prop) (by fun_prop))
  have hc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have hre (x y : ℂ) : ((a • x + b • y) : ℂ).re = a * x.re + b * y.re := by simp
    refine ⟨?_, ?_⟩
    · rw [hre]
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        simpa using hy.1
      · nlinarith [mul_pos ha hx.1, mul_nonneg hb hy.1.le]
    · have h2 : (a • x + b • y) / τ = a • (x / τ) + b • (y / τ) := by
        simp only [real_smul]
        ring
      rw [h2, hre]
      have h3 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      refine (mul_le_mul_of_nonneg_left h3 hA0).trans_lt ?_
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        simpa using hy.2
      · nlinarith [mul_lt_mul_of_pos_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2.le hb]
  have hd : DifferentiableOn ℂ (fun v => rayIntegral g v τ) D := fun x hx =>
    (differentiableAt_rayIntegral hA0 hA differentiable_id (differentiable_const τ) hx.1
      hx.2).differentiableWithinAt
  refine ho.is_const_of_deriv_eq_zero hc.isPreconnected hd (fun x hx => ?_) (x := v) (y := w)
    ⟨h0, h1⟩ ⟨h0', h1'⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simpa using hx.1
  have h2 := ((hd x hx).differentiableAt (ho.mem_nhds hx)).hasDerivAt
  have h3 : HasDerivAt (fun l : ℝ => (l : ℂ) * x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const x
  have h4 := h2.comp_of_eq (1 : ℝ) h3 (by simp)
  have h5 : HasDerivAt (fun l : ℝ => rayIntegral g (l * x) τ) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (rayIntegral g x τ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with l hl
    exact rayIntegral_mul hl g x τ
  exact (mul_eq_zero.1 (h4.unique h5)).resolve_right hx0

include hA0 hA in
/-- The Laplace integral is the Borel sum in every direction of the half-plane in which it
converges. -/
theorem hasBorelSumAlong_rayIntegral (hg : HasFPowerSeriesAt g (borelSeries f) 0) {v τ : ℂ} {β : ℝ}
    (h0 : 0 < s * v.re) (h1 : A * ‖v‖ < (v / τ).re) (h0' : 0 < s * ((Circle.exp β : ℂ) * τ).re)
    (h1' : A * ‖τ‖ < Real.cos β) : HasBorelSumAlong f τ β (rayIntegral g v τ) := by
  have hτ : τ ≠ 0 := by
    rintro rfl
    simp at h0'
  set w : ℂ := Circle.exp β * τ with hw
  have hwτ : w / τ = Circle.exp β := mul_div_cancel_right₀ _ hτ
  have h2 : A * ‖w‖ < (w / τ).re := by
    rwa [hwτ, hw, norm_mul, Circle.norm_coe, one_mul, LogLaplace.re_circle]
  obtain ⟨K, c, hc, h⟩ := exists_norm_rayIntegrand_le hA0 hA h0' h2
  have h := h.self_of_nhds
  rw [rayIntegral_congr hA0 hA h0 h1 h0' h2]
  refine ⟨g, hg, fun t ht => by simpa only [mul_assoc] using (h t ht).1, ?_⟩
  have hint : IntegrableOn (fun t : ℝ => w / τ * cexp (-(t * (w / τ))) * g (t * w)) (Ioi 0) := by
    refine Integrable.mono' (g := fun t => K * Real.exp (-(c * t))) ?_ ?_ ?_
    · simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul K
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ContinuousAt.continuousWithinAt
        (ContinuousAt.mul (by fun_prop) ?_)) measurableSet_Ioi
      exact ContinuousAt.comp_of_eq (h t (le_of_lt ht)).1.continuousAt (by fun_prop) rfl
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => (h t (le_of_lt ht)).2.2)
  refine (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).congr fun R => ?_
  simp only [id, hwτ, mul_assoc, ← hw]

include hA0 hA in
/-- **Borel sums continue to a horodisc.**  The Borel sums in the directions of a half-plane in
which the transform grows at most exponentially are the values of one analytic function on a disc
that touches the real axis at the origin. -/
theorem exists_horodiscSum (hg : HasFPowerSeriesAt g (borelSeries f) 0) (hs : |s| = 1) {ε R : ℝ}
    (hε : |ε| = 1) (hR : A ≤ R) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {τ | R * normSq τ < ε * τ.im} ∧
      ∀ τ, R * normSq τ < ε * τ.im → ∀ β : ℝ, 0 < s * ((Circle.exp β : ℂ) * τ).re →
        A * ‖τ‖ < Real.cos β → HasBorelSumAlong f τ β (L τ) := by
  have key (τ : ℂ) (hτ : R * normSq τ < ε * τ.im) :
      ∃ v : ℂ, 0 < s * v.re ∧ A * ‖v‖ < (v / τ).re := by
    have h0 : A * ‖(ε * I : ℂ)‖ < ((ε * I : ℂ) / τ).re := by
      have hτ0 : 0 < normSq τ := normSq_pos.2 fun h => by simp [h] at hτ
      have h1 : ((ε * I : ℂ) / τ).re = ε * τ.im / normSq τ := by
        simp [div_re]
      rw [h1, lt_div_iff₀ hτ0, norm_mul, norm_I, norm_real, Real.norm_eq_abs, hε]
      nlinarith
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, A * ‖(s * δ + ε * I : ℂ)‖ < ((s * δ + ε * I : ℂ) / τ).re := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)
      simpa using h0
    obtain ⟨δ, h3, hδ⟩ := (h2.and self_mem_nhdsWithin).exists
    refine ⟨_, ?_, h3⟩
    have h4 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    have h5 : (s * δ + ε * I : ℂ).re = s * δ := by simp
    rw [h5, ← mul_assoc, h4, one_mul]
    exact hδ
  choose! v hv using key
  refine ⟨fun τ => rayIntegral g (v τ) τ, fun τ hτ => ?_, fun τ hτ β h0 h1 =>
    hasBorelSumAlong_rayIntegral hA0 hA hg (hv τ hτ).1 (hv τ hτ).2 h0 h1⟩
  obtain ⟨h0, h1⟩ := hv τ hτ
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.congr_of_eventuallyEq
    (differentiableAt_rayIntegral hA0 hA (differentiable_const (v τ)) differentiable_id h0 h1) ?_)
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have h2 : ∀ᶠ z in 𝓝 τ, A * ‖v τ‖ < (v τ / z).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp
      (continuousAt_const.div continuousAt_id hτ0)) h1
  filter_upwards [(isOpen_horodisc ε R).mem_nhds hτ, h2] with z hz h3
  exact rayIntegral_congr hA0 hA (hv z hz).1 (hv z hz).2 h0 h3

end HalfPlane

section Horodisc

variable {f : PowerSeries ℂ} {A s ε R : ℝ} {L : ℂ → ℂ}

/-- The function on the horodisc continues the Borel sums in the directions just below `θ`. -/
theorem continuesSumsBelow_horodisc (hA0 : 0 ≤ A)
    (hd : DifferentiableOn ℂ L {τ | R * normSq τ < ε * τ.im})
    (hL : ∀ τ, R * normSq τ < ε * τ.im → ∀ β : ℝ, 0 < s * ((Circle.exp β : ℂ) * τ).re →
        A * ‖τ‖ < Real.cos β → HasBorelSumAlong f τ β (L τ)) {θ : ℝ}
    (hθ : ∀ α ∈ Ioo (θ - π / 2) θ, 0 < s * Real.cos α) :
    f.ContinuesSumsBelow θ {τ | R * normSq τ < ε * τ.im} L := by
  refine ⟨(hd.analyticOnNhd (isOpen_horodisc ε R)).analyticOn, π / 2, by positivity,
    fun α hα η hη => ⟨η / (A + 1), by positivity, fun τ hτ h0 h1 => ?_⟩⟩
  have hτ0 : 0 < ‖τ‖ := norm_pos_iff.2 fun h => by simp [h] at hτ
  refine hL τ hτ _ ?_ ?_
  · rw [LogLaplace.re_dir, mul_left_comm]
    exact mul_pos hτ0 (hθ α hα)
  · rw [LogLaplace.re_mul_circle_neg, mul_comm] at h1
    rw [lt_div_iff₀ (by positivity)] at h0
    have h2 := le_of_mul_le_mul_left h1 hτ0
    nlinarith

/-- The continuation of the sums to a horodisc is unique. -/
theorem ContinuesSumsBelow.eqOn_horodisc {θ : ℝ} (hR : 0 < R) (hε : |ε| = 1)
    (hθ : ∀ α ∈ Ioo (θ - π / 2) θ, Real.cos α ≠ 0) {G G' : ℂ → ℂ}
    (h : f.ContinuesSumsBelow θ {τ | R * normSq τ < ε * τ.im} G)
    (h' : f.ContinuesSumsBelow θ {τ | R * normSq τ < ε * τ.im} G') :
    EqOn G G' {τ | R * normSq τ < ε * τ.im} := by
  obtain ⟨ha, δ, hδ, h⟩ := h
  obtain ⟨ha', δ', hδ', h'⟩ := h'
  obtain ⟨α, h1, h2⟩ := exists_between (max_lt (max_lt (sub_lt_self θ hδ) (sub_lt_self θ hδ'))
    (sub_lt_self θ (half_pos Real.pi_pos)))
  have hα := hθ α ⟨(le_max_right _ _).trans_lt h1, h2⟩
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hc : 0 < 1 + ε * Real.sin α := by
    have h3 : 0 < Real.cos α ^ 2 := by positivity
    nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (1 + ε * Real.sin α)]
  set c := 1 + ε * Real.sin α with hcdef
  obtain ⟨r, hr, h⟩ := h α ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt h1, h2⟩
    (c / 4) (by positivity)
  obtain ⟨r', hr', h'⟩ := h' α ⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt h1, h2⟩
    (c / 4) (by positivity)
  have hP : (Circle.exp α : ℂ) * Circle.exp (-α) = 1 := by
    rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  -- the points `x (exp (iα) + εi)` lie in the horodisc for small `x`, near the direction `α`
  let w (x : ℝ) : ℂ := x * (Circle.exp α + ε * I)
  have hw1 (x : ℝ) : (w x * Circle.exp (-α)).re = x * c := by
    simp only [w]
    rw [mul_assoc, add_mul, hP, re_ofReal_mul, add_re, one_re, mul_assoc, re_ofReal_mul, I_mul_re,
      LogLaplace.im_circle, Real.sin_neg, neg_neg]
  have hw2 (x : ℝ) : ε * (w x).im = x * c := by
    simp only [w]
    rw [im_ofReal_mul, add_im, LogLaplace.im_circle, im_ofReal_mul, I_im]
    linear_combination x * hε2
  have hw3 (x : ℝ) : normSq (w x) = 2 * x ^ 2 * c := by
    simp only [w]
    rw [normSq_mul, normSq_ofReal, normSq_apply, add_re, add_im, LogLaplace.im_circle,
      LogLaplace.re_circle, im_ofReal_mul, re_ofReal_mul, I_im, I_re]
    linear_combination x ^ 2 * (Real.sin_sq_add_cos_sq α + hε2)
  have hw4 (x : ℝ) (hx : 0 ≤ x) : ‖w x‖ ≤ 2 * x := by
    simp only [w]
    rw [norm_mul, norm_real, Real.norm_of_nonneg hx, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) hx
    rw [Circle.norm_coe, norm_mul, norm_I, norm_real, Real.norm_eq_abs, hε]
    norm_num
  obtain ⟨x, hx0, hx⟩ := exists_between (lt_min (lt_min (half_pos hr) (half_pos hr'))
    (one_div_pos.2 (mul_pos two_pos hR)))
  have hxr : 2 * x < r := by linarith [hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
  have hxr' : 2 * x < r' := by linarith [hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
  have hxR : x * (2 * R) < 1 := (lt_div_iff₀ (by positivity)).1 (hx.trans_le (min_le_right _ _))
  have hwU : R * normSq (w x) < ε * (w x).im := by
    rw [hw2, hw3]
    nlinarith [mul_pos hx0 hc]
  have hU : ∀ᶠ z in 𝓝 (w x), R * normSq z < ε * z.im := (isOpen_horodisc ε R).mem_nhds hwU
  have hopen : ∀ᶠ z : ℂ in 𝓝 (w x), ‖z‖ < r ∧ ‖z‖ < r' ∧ R * normSq z < ε * z.im ∧
      c / 4 * ‖z‖ < (z * (Circle.exp (-α) : ℂ)).re := by
    refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      ((hw4 x hx0.le).trans_lt hxr)).and ((ContinuousAt.eventually_lt (by fun_prop)
        continuousAt_const ((hw4 x hx0.le).trans_lt hxr')).and
          (hU.and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_)))
    rw [hw1]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hw4 x hx0.le) (by positivity)) ?_
    nlinarith [mul_pos hx0 hc]
  have heq : G =ᶠ[𝓝 (w x)] G' := hopen.mono fun z hz =>
    LogLaplace.sum_unique (h z hz.2.2.1 hz.1 hz.2.2.2.le) (h' z hz.2.2.1 hz.2.1 hz.2.2.2.le)
  rw [(isOpen_horodisc ε R).analyticOn_iff_analyticOnNhd] at ha ha'
  exact ha.eqOn_of_preconnected_of_eventuallyEq ha' (convex_horodisc hR.le).isPreconnected hwU heq

end Horodisc

end PowerSeries

end
