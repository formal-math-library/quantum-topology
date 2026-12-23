/-
The integral of the Jacobian of a function on the strip whose edges have primitives with limits.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeStokes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Stokes' formula on the whole strip

The integral of the Jacobian of a bounded function of finite Dirichlet integral on the strip is
given by the two edges: if the imaginary part times the differential of the real part has along each
edge a primitive with limits at both ends, it is the difference of the two growths.  So the
Dirichlet integral is the square integral of `∂F/∂s + i ∂F/∂t` with twice this number added.

## Main results

* `FurtherProofs.NeckTriangles.tendsto_integral_deriv_mul`: the integral along one edge.
* `FurtherProofs.NeckTriangles.integral_jacobian_eq`: the integral of the Jacobian.
* `FurtherProofs.NeckTriangles.dirichlet_eq_add`: the Dirichlet integral.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Pinch

/-- **The integral along an edge.**  The derivatives of cut-offs of bounded variation that tend to
one, against a function with limits at both ends. -/
theorem tendsto_integral_deriv_mul {g g' : ℕ → ℝ → ℝ} {A A' : ℝ → ℝ} {l u : ℝ} {V : ℝ≥0}
    {R : ℕ → ℝ} (hg : ∀ n t, HasDerivAt (g n) (g' n t) t) (hg' : ∀ n, Continuous (g' n))
    (hg01 : ∀ n t, g n t ∈ Icc (0 : ℝ) 1) (hg1 : ∀ t, ∀ᶠ n in atTop, g n t = 1)
    (hV : ∀ᶠ n in atTop, ∫⁻ t, ‖g' n t‖ₑ ≤ V)
    (hR : ∀ n t, R n < |t| → g n t = 0) (hA : ∀ t, HasDerivAt A (A' t) t) (hA' : Continuous A')
    (hl : Tendsto A atBot (𝓝 l)) (hu : Tendsto A atTop (𝓝 u)) :
    Tendsto (fun n => ∫ t in Ioc (-(R n + 1)) (R n + 1), g' n t * A t) atTop (𝓝 (l - u)) := by
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun t => (hA t).continuousAt
  have hgc : ∀ n, Continuous (g n) := fun n =>
    continuous_iff_continuousAt.2 fun t => (hg n t).continuousAt
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ : ℝ := ε / (2 * V + 2) with hδ
  have hδ0 : 0 < δ := by positivity
  -- far from zero the function is near its limits
  obtain ⟨T, hT0, hTl, hTu⟩ : ∃ T > 0, (∀ t ≤ -T, |A t - l| ≤ δ) ∧ ∀ t ≥ T, |A t - u| ≤ δ := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hl δ hδ0)
    obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hu δ hδ0)
    refine ⟨max 1 (max (-a) b), by positivity, fun t ht => (ha t ?_).le, fun t ht => (hb t ?_).le⟩
    · linarith [le_max_left (-a) b, le_max_right 1 (max (-a) b)]
    · exact (le_max_right (-a) b).trans ((le_max_right 1 (max (-a) b)).trans ht)
  -- the part in the middle
  have hmid : Tendsto (fun n => ∫ t in -T..T, g' n t * A t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ t in -T..T, g n t * A' t) atTop (𝓝 (∫ t in -T..T, A' t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => ‖A' t‖)
        (Eventually.of_forall fun n => ((hgc n).mul hA').aestronglyMeasurable)
        (Eventually.of_forall fun n => Eventually.of_forall fun t _ => ?_)
        (hA'.norm.intervalIntegrable _ _) (Eventually.of_forall fun t _ => ?_)
      · rw [norm_mul, Real.norm_of_nonneg (hg01 n t).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hg01 n t).2
      · exact tendsto_const_nhds.congr' ((hg1 t).mono fun n hn => by simp only [hn, one_mul])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hA t)
      (hA'.intervalIntegrable _ _)] at h1
    have h2 : Tendsto (fun n => A T - A (-T) - ∫ t in -T..T, g n t * A' t) atTop (𝓝 0) := by
      simpa using h1.const_sub (A T - A (-T))
    refine h2.congr' ?_
    filter_upwards [hg1 T, hg1 (-T)] with n h3 h4
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hg n t) (fun t _ => hA t)
      ((hg' n).intervalIntegrable _ _) (hA'.intervalIntegrable _ _), h3, h4]
    ring
  filter_upwards [Metric.tendsto_nhds.1 hmid δ hδ0, hg1 T, hg1 (-T), hV] with n h1 h3 h4 hVn
  have hTR : T ≤ R n := by
    by_contra h
    rw [hR n T ((not_le.1 h).trans_le (le_abs_self T))] at h3
    exact zero_ne_one h3
  have hc : Continuous fun t => g' n t * A t := (hg' n).mul hAc
  -- the parts outside
  have key : ∀ {a b c : ℝ}, a ≤ b → (∀ t ∈ Ioc a b, |A t - c| ≤ δ) →
      |(∫ t in a..b, g' n t * A t) - c * (g n b - g n a)| ≤ δ * V := by
    intro a b c hab hc'
    have h5 : (∫ t in a..b, g' n t * A t) - c * (g n b - g n a) =
        ∫ t in a..b, g' n t * (A t - c) := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg n t)
        ((hg' n).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
          (((hg' n).const_mul c).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [h5, intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
    have h6 : ‖∫ t in Ioc a b, g' n t * (A t - c)‖ₑ ≤ ENNReal.ofReal (δ * V) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [ENNReal.ofReal_mul hδ0.le, ENNReal.ofReal_coe_nnreal]
      refine le_trans ?_ (mul_le_mul_right hVn (ENNReal.ofReal δ))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
        (setLIntegral_le_lintegral (Ioc a b) _)
      rw [enorm_mul, mul_comm]
      exact mul_le_mul_left (by
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hc' t ht)) _
    rw [← ofReal_norm] at h6
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6
  have h5 := key (a := -(R n + 1)) (b := -T) (c := l)
      (neg_le_neg (le_add_of_le_of_nonneg hTR zero_le_one)) fun t ht => hTl t ht.2
  have h6 := key (a := T) (b := R n + 1) (c := u) (le_add_of_le_of_nonneg hTR zero_le_one) fun t ht
      => hTu t ht.1.le
  have hR1 : R n < |R n + 1| := (lt_add_one _).trans_le (le_abs_self _)
  rw [hR n _ hR1, h3] at h6
  rw [h4, hR n (-(R n + 1)) (by rwa [abs_neg])] at h5
  have hi := fun a b : ℝ => hc.intervalIntegrable (μ := volume) a b
  have h8 : ∫ t in -(R n + 1)..R n + 1, g' n t * A t = (∫ t in -(R n + 1)..-T, g' n t * A t) +
      (∫ t in -T..T, g' n t * A t) + ∫ t in T..R n + 1, g' n t * A t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [← intervalIntegral.integral_of_le (neg_le_self (add_nonneg (hT0.le.trans hTR) zero_le_one)),
      Real.dist_eq, h8]
  rw [Real.dist_0_eq_abs] at h1
  have h7 : ε = δ * V + (δ * V + 2 * δ) := by
    rw [hδ]
    field_simp
    ring
  rw [h7]
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h5 h6
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h1.1, h1.2]

variable {F : ℝ × ℝ → ℂ} {E : Set (ℝ × ℝ)}

/-- **The edges** give at last the integral of the Jacobian. -/
theorem IsCutoff.tendsto_integral_edges {V : ℝ≥0} {ρ : ℕ → ℝ × ℝ → ℝ} (hρ : IsCutoff E V ρ)
    {R : ℕ → ℝ} (hR0 : ∀ n, 0 ≤ R n) (hR : ∀ n, ∀ q : ℝ × ℝ, R n < |q.2| → ρ n =ᶠ[𝓝 q] 0)
    (hEf : E.Finite) (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ)) {A : ℝ → ℝ → ℝ} {M : ℝ}
    (hA : ∀ a t : ℝ, a = 0 ∨ a = 1 → (a, t) ∉ E → ∀ x : ℝ,
      HasDerivAt (fun r => (F (a, r)).re) x t → HasDerivAt (A a) ((F (a, t)).im * x) t)
    (hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M)
    (hfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤) :
    Tendsto (fun n => ∫ t in Ioc (-(R n + 1)) (R n + 1),
      (fderiv ℝ (ρ n) (1, t) (0, 1) * A 1 t - fderiv ℝ (ρ n) (0, t) (0, 1) * A 0 t)) atTop
      (𝓝 (∫ q in openStrip, jacobian F q)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨by simp, mem_univ _⟩)
  have hSm : MeasurableSet openStrip := measurableSet_Ioo.prod MeasurableSet.univ
  have hG := integrableOn_sqLength hfin
  have hre := fun v => Complex.measurable_re.comp (measurable_partial F v)
  have him := fun v => Complex.measurable_im.comp (measurable_partial F v)
  have hjac : IntegrableOn (jacobian F) openStrip := hG.mono'
    (((hre _).mul (him _)).sub ((hre _).mul (him _))).aestronglyMeasurable
    (Eventually.of_forall (abs_jacobian_le F))
  -- the gradients of the cut-offs
  set g : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (M * (‖partialS F q‖ + ‖partialT F q‖)) with hg
  have hgm : Measurable g := (((measurable_partial F _).norm.add
    (measurable_partial F _).norm).const_mul M).ennreal_ofReal
  have hgfin : ∫⁻ q in openStrip, g q ^ 2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2 * M ^ 2)) hfin)
      ((lintegral_mono fun q => ?_).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
    rw [hg, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, sqLength, mul_assoc, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
    nlinarith [sq_nonneg (‖partialS F q‖ - ‖partialT F q‖)]
  have hlim := hρ.tendsto_lintegral hEf.countable hgm hgfin
  set G : ℕ → ℝ × ℝ → ℝ := fun n q => fderiv ℝ (ρ n) q (0, 1) * (F q).im * (partialS F q).re -
    fderiv ℝ (ρ n) q (1, 0) * (F q).im * (partialT F q).re with hGdef
  have hd : ∀ (n : ℕ) (q v : ℝ × ℝ), ‖v‖ ≤ 1 → |fderiv ℝ (ρ n) q v| ≤ ‖fderiv ℝ (ρ n) q‖ :=
    fun n q v hv => ((fderiv ℝ (ρ n) q).le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hGle : ∀ n, ∀ q ∈ openStrip, ‖G n q‖ₑ ≤ ‖fderiv ℝ (ρ n) q‖ₑ * g q := by
    intro n q hq
    rw [hg, ← ofReal_norm (fderiv ℝ (ρ n) q), ← ofReal_norm (G n q),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hFq : |(F q).im| ≤ M :=
      (Complex.abs_im_le_norm _).trans (hM q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩)
    refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq
      (show ‖fderiv ℝ (ρ n) q‖ * M * ‖partialS F q‖ + ‖fderiv ℝ (ρ n) q‖ * M * ‖partialT F q‖ = _
        by ring)) <;> rw [abs_mul, abs_mul]
    · gcongr
      exacts [hd n q _ (by simp [Prod.norm_def]), Complex.abs_re_le_norm _]
    · gcongr
      exacts [hd n q _ (by simp [Prod.norm_def]), Complex.abs_re_le_norm _]
  have hle : ∀ n, ∫⁻ q in openStrip, ‖G n q‖ₑ ≤ ∫⁻ q in openStrip, ‖fderiv ℝ (ρ n) q‖ₑ * g q :=
    fun n => setLIntegral_mono' hSm (hGle n)
  have hconv : Tendsto (fun n => ∫ q in openStrip, ρ n q * jacobian F q) atTop
      (𝓝 (∫ q in openStrip, jacobian F q)) := by
    refine tendsto_integral_of_dominated_convergence (sqLength F)
      (fun n => (hρ.contDiff n).continuous.aestronglyMeasurable.mul hjac.aestronglyMeasurable)
      hG (fun n => Eventually.of_forall fun q => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ.mem_Icc n q).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hρ.mem_Icc n q).2).trans (abs_jacobian_le F q)
    · have hE0 : volume E = 0 := Measure.volume_eq_prod ℝ ℝ ▸ hEf.measure_zero (volume.prod volume)
      filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hE0)] with q hq
      refine tendsto_const_nhds.congr' ((hρ.eq_one q hq).mono fun n hn => ?_)
      simp [hn.eq_of_nhds]
  have hG0 : Tendsto (fun n => ∫ q in openStrip, G n q) atTop (𝓝 0) := by
    refine tendsto_zero_iff_enorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim (fun _ => zero_le) fun n => ?_)
    exact (enorm_integral_le_lintegral_enorm _).trans (hle n)
  have hsum := hconv.add hG0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hlim.eventually_lt_const ENNReal.zero_lt_top] with n hfin'
  have hρj : IntegrableOn (fun q => ρ n q * jacobian F q) openStrip :=
    hjac.bdd_mul (hρ.contDiff n).continuous.aestronglyMeasurable
      (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ.mem_Icc n q).1]; exact (hρ.mem_Icc n q).2)
  have hGi : IntegrableOn (G n) openStrip := by
    refine ⟨AEStronglyMeasurable.sub ?_ ?_, (hle n).trans_lt hfin'⟩ <;>
      exact (((((hρ.contDiff n).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable.mul
          ((Complex.continuous_im.comp_continuousOn (hc.mono (prod_mono Ioo_subset_Icc_self
            subset_rfl))).aestronglyMeasurable hSm)).mul (hre _).aestronglyMeasurable)
  rw [← integral_add hρj hGi]
  exact integral_cutoff_jacobian_of_primitive hEf hc hsm hA (hρ.contDiff n) (hR0 n) (hR n)
    (hρ.eq_zero n)

/-- **The integral of the Jacobian** of a function whose edges have primitives with limits. -/
theorem integral_jacobian_eq (hEf : E.Finite) (hEO : E ⊆ openStrip)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ)) {A : ℝ → ℝ → ℝ} {l u : ℝ → ℝ} {M : ℝ}
    (hA : ∀ a t : ℝ, a = 0 ∨ a = 1 → ∀ x : ℝ, HasDerivAt (fun r => (F (a, r)).re) x t →
      HasDerivAt (A a) ((F (a, t)).im * x) t)
    (hl : ∀ a, a = 0 ∨ a = 1 → Tendsto (A a) atBot (𝓝 (l a)))
    (hu : ∀ a, a = 0 ∨ a = 1 → Tendsto (A a) atTop (𝓝 (u a)))
    (hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M)
    (hfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤) :
    ∫ q in openStrip, jacobian F q = u 0 - l 0 - (u 1 - l 1) := by
  obtain ⟨V, hV⟩ := exists_isCutoff
  obtain ⟨ρ, hρ, hρR⟩ := hV E hEf (hEO.trans subset_union_right)
  choose R hR0 hR using hρR
  have hlim := hρ.tendsto_integral_edges hR0 hR hEf hc hsm
    (fun a t ha _ x hx => hA a t ha x hx) hM hfin
  have hoff : ∀ a t : ℝ, a = 0 ∨ a = 1 → ((a, t) : ℝ × ℝ) ∉ E := fun a t ha h => by
    have h1 := (hEO h).1
    rcases ha with rfl | rfl
    exacts [h1.1.ne rfl, h1.2.ne rfl]
  set S' : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ with hS'
  have hmem : ∀ a t : ℝ, a = 0 ∨ a = 1 → ((a, t) : ℝ × ℝ) ∈ S' := fun a t ha =>
    ⟨⟨by rcases ha with rfl | rfl <;> simp, mem_univ _⟩, hoff a t ha⟩
  have hud : UniqueDiffOn ℝ S' :=
    (UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ).inter hEf.isClosed.isOpen_compl
  have hAd : ∀ a t : ℝ, a = 0 ∨ a = 1 →
      HasDerivAt (A a) ((F (a, t)).im * (fderivWithin ℝ F S' (a, t) (0, 1)).re) t := by
    intro a t ha
    refine hA a t ha _ ?_
    have h := ((hsm.differentiableOn (by norm_num)) _ (hmem a t ha)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt (f := fun r : ℝ => ((a, r) : ℝ × ℝ)) t (s := univ)
        ((hasDerivAt_const t a).prodMk (hasDerivAt_id t)).hasDerivWithinAt fun r _ => hmem a r ha
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt univ_mem)
  have hρc : ∀ (n : ℕ) (a : ℝ), Continuous fun t => fderiv ℝ (ρ n) (a, t) (0, 1) := fun n a =>
    (((hρ.contDiff n).continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (Continuous.prodMk_right a)
  -- one edge
  have hedge : ∀ a : ℝ, a = 0 ∨ a = 1 → Tendsto (fun n => ∫ t in Ioc (-(R n + 1)) (R n + 1),
      fderiv ℝ (ρ n) (a, t) (0, 1) * A a t) atTop (𝓝 (l a - u a)) := by
    intro a ha
    refine tendsto_integral_deriv_mul (g := fun n t => ρ n (a, t)) (V := V)
      (fun n t => ((hρ.contDiff n).differentiable one_ne_zero (a, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))) (fun n => hρc n a)
      (fun n t => hρ.mem_Icc n _)
      (fun t => (hρ.eq_one _ (hoff a t ha)).mono fun n hn => hn.eq_of_nhds) ?_
      (fun n t ht => (hR n (a, t) ht).eq_of_nhds) (fun t => hAd a t ha) ?_ (hl a ha) (hu a ha)
    · filter_upwards [hρ.edge_le a ha] with n hn
      refine (lintegral_mono fun t => ?_).trans hn
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (((fderiv ℝ (ρ n) (a, t)).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def])))
    · have hcl : ContinuousOn (fun t : ℝ => ((a, t) : ℝ × ℝ)) univ :=
        (Continuous.prodMk_right a).continuousOn
      refine (Complex.continuous_im.comp ?_).mul (Complex.continuous_re.comp ?_)
      · exact continuousOn_univ.1 (hc.comp hcl fun t _ => (hmem a t ha).1)
      · exact continuousOn_univ.1 (((hsm.continuousOn_fderivWithin hud (by norm_num)).comp hcl
          fun t _ => hmem a t ha).clm_apply continuousOn_const)
  have hint : ∀ (n : ℕ) (a : ℝ), a = 0 ∨ a = 1 → IntegrableOn
      (fun t => fderiv ℝ (ρ n) (a, t) (0, 1) * A a t) (Ioc (-(R n + 1)) (R n + 1)) := fun n a ha =>
    (((hρc n a).mul (continuous_iff_continuousAt.2 fun t => (hAd a t ha).continuousAt)).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine (tendsto_nhds_unique (((hedge 1 (Or.inr rfl)).sub (hedge 0 (Or.inl rfl))).congr fun n =>
    (integral_sub (hint n 1 (Or.inr rfl)) (hint n 0 (Or.inl rfl))).symm) hlim).symm.trans (by ring)

/-- **The Dirichlet integral** of such a function. -/
theorem dirichlet_eq_add (hEf : E.Finite) (hEO : E ⊆ openStrip)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ)) {A : ℝ → ℝ → ℝ} {l u : ℝ → ℝ} {M : ℝ}
    (hA : ∀ a t : ℝ, a = 0 ∨ a = 1 → ∀ x : ℝ, HasDerivAt (fun r => (F (a, r)).re) x t →
      HasDerivAt (A a) ((F (a, t)).im * x) t)
    (hl : ∀ a, a = 0 ∨ a = 1 → Tendsto (A a) atBot (𝓝 (l a)))
    (hu : ∀ a, a = 0 ∨ a = 1 → Tendsto (A a) atTop (𝓝 (u a)))
    (hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M)
    (hfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤) :
    (∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q)).toReal =
      (∫⁻ q in openStrip,
        ENNReal.ofReal (‖partialS F q + Complex.I * partialT F q‖ ^ 2)).toReal +
        2 * (u 0 - l 0 - (u 1 - l 1)) := by
  have hG := integrableOn_sqLength hfin
  have hre := fun v => Complex.measurable_re.comp (measurable_partial F v)
  have him := fun v => Complex.measurable_im.comp (measurable_partial F v)
  have hJ : IntegrableOn (jacobian F) openStrip := hG.mono'
    (((hre _).mul (him _)).sub ((hre _).mul (him _))).aestronglyMeasurable
    (Eventually.of_forall (abs_jacobian_le F))
  have hd : IntegrableOn (fun q => sqLength F q - 2 * jacobian F q) openStrip :=
    hG.sub (hJ.const_mul 2)
  have h0 : ∀ q, 0 ≤ sqLength F q - 2 * jacobian F q := fun q =>
    (sq_nonneg _).trans_eq (norm_sq_dbar F q)
  simp only [norm_sq_dbar]
  rw [← integral_jacobian_eq hEf hEO hc hsm hA hl hu hM hfin,
    ← ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall (sqLength_nonneg F)),
    ← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall h0),
    ENNReal.toReal_ofReal (integral_nonneg (sqLength_nonneg F)),
    ENNReal.toReal_ofReal (integral_nonneg h0), integral_sub hG (hJ.const_mul 2),
    integral_const_mul]
  exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)

end FurtherProofs.NeckTriangles

end
