/-
The Dirichlet integral of a function on the strip with edges on graphs.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.EdgeCutoffs

/-!
# The Dirichlet integral for edges on graphs

The Jacobian of a function on the strip is, up to sign, the differential of its imaginary part times
the differential of its real part.  If this form has along the edges a small primitive, the integral
of the Jacobian is small, so the Dirichlet integral is at most the square integral of
`∂F/∂s + i ∂F/∂t` and a small error.  The edges may be on three curves, with a corner at one point.

## Main results

* `FurtherProofs.NeckTriangles.integral_cutoff_jacobian_of_primitive`: Stokes' formula with a
  cut-off.
* `FurtherProofs.NeckTriangles.exists_abs_integral_jacobian_le`: the integral of the Jacobian.
* `FurtherProofs.NeckTriangles.exists_dirichlet_le`: the Dirichlet integral.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Pinch

variable {F : ℝ × ℝ → ℂ} {E : Set (ℝ × ℝ)}

/-- **Stokes' formula with a cut-off** for a function whose edges have a primitive of the imaginary
part times the differential of the real part. -/
theorem integral_cutoff_jacobian_of_primitive (hEf : E.Finite)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ)) {A : ℝ → ℝ → ℝ}
    (hA : ∀ a t : ℝ, a = 0 ∨ a = 1 → (a, t) ∉ E → ∀ x : ℝ,
      HasDerivAt (fun r => (F (a, r)).re) x t → HasDerivAt (A a) ((F (a, t)).im * x) t)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {R : ℝ} (hR : 0 ≤ R)
    (hfar : ∀ q : ℝ × ℝ, R < |q.2| → ρ =ᶠ[𝓝 q] 0) (hρE : ∀ e ∈ E, ρ =ᶠ[𝓝 e] 0) :
    ∫ q in openStrip, (ρ q * jacobian F q + (fderiv ℝ ρ q (0, 1) * (F q).im * (partialS F q).re -
      fderiv ℝ ρ q (1, 0) * (F q).im * (partialT F q).re)) =
      ∫ t in Ioc (-(R + 1)) (R + 1),
        (fderiv ℝ ρ (1, t) (0, 1) * A 1 t - fderiv ℝ ρ (0, t) (0, 1) * A 0 t) := by
  set S' : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ with hS'
  have hu : UniqueDiffOn ℝ S' :=
    (UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ).inter hEf.isClosed.isOpen_compl
  set D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℂ) := fderivWithin ℝ F S' with hD
  have hDc : ContinuousOn D S' := hsm.continuousOn_fderivWithin hu (by norm_num)
  set K : Set (ℝ × ℝ) := Icc ((0, -(R + 1)) : ℝ × ℝ) (1, R + 1) with hK
  have hKS : K ⊆ Icc (0 : ℝ) 1 ×ˢ univ := fun q hq => ⟨⟨hq.1.1, hq.2.1⟩, mem_univ _⟩
  have hdρ : ∀ v : ℝ × ℝ, Continuous fun q => fderiv ℝ ρ q v := fun v =>
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- a function that has the cut-off as a factor is continuous on the rectangle
  have hcont : ∀ h : ℝ × ℝ → ℝ, ContinuousOn h (K ∩ Eᶜ) →
      (∀ q, ρ =ᶠ[𝓝 q] 0 → h q = 0) → ContinuousOn h K := by
    intro h hh hz q hq
    by_cases hqE : q ∈ E
    · have : h =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(hρE q hqE).eventuallyEq_nhds] with y hy using hz y hy
      exact (continuousAt_const.congr this.symm).continuousWithinAt
    · exact (hh q ⟨hq, hqE⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (hEf.isClosed.isOpen_compl.mem_nhds hqE)))
  have hsub : K ∩ Eᶜ ⊆ S' := inter_subset_inter_left _ hKS
  have him : ContinuousOn (fun q => (F q).im) (K ∩ Eᶜ) :=
    Complex.continuous_im.comp_continuousOn (hc.mono (inter_subset_left.trans hKS))
  have himD : ∀ v : ℝ × ℝ, ContinuousOn (fun q => (D q v).im) (K ∩ Eᶜ) := fun v =>
    Complex.continuous_im.comp_continuousOn ((hDc.mono hsub).clm_apply continuousOn_const)
  have hreD : ∀ v : ℝ × ℝ, ContinuousOn (fun q => (D q v).re) (K ∩ Eᶜ) := fun v =>
    Complex.continuous_re.comp_continuousOn ((hDc.mono hsub).clm_apply continuousOn_const)
  set f : ℝ × ℝ → ℝ := fun q => -(ρ q * (F q).im * (D q (0, 1)).re) with hf
  set g : ℝ × ℝ → ℝ := fun q => ρ q * (F q).im * (D q (1, 0)).re with hg
  set H : ℝ × ℝ → ℝ := fun q => ρ q * ((D q (1, 0)).re * (D q (0, 1)).im -
    (D q (0, 1)).re * (D q (1, 0)).im) + (fderiv ℝ ρ q (0, 1) * (F q).im * (D q (1, 0)).re -
      fderiv ℝ ρ q (1, 0) * (F q).im * (D q (0, 1)).re) with hH
  have hfc : ContinuousOn f K := hcont f (((hρ.continuous.continuousOn).mul him).mul (hreD _)).neg
    fun q hq => by simp [hf, hq.eq_of_nhds]
  have hgc : ContinuousOn g K := hcont g (((hρ.continuous.continuousOn).mul him).mul (hreD _))
    fun q hq => by simp [hg, hq.eq_of_nhds]
  have hHc : ContinuousOn H K := hcont H (((hρ.continuous.continuousOn).mul
    (((hreD _).mul (himD _)).sub ((hreD _).mul (himD _)))).add
      ((((hdρ _).continuousOn).mul him).mul (hreD _) |>.sub
        ((((hdρ _).continuousOn).mul him).mul (hreD _)))) fun q hq => by
    simp [hH, hq.eq_of_nhds, hq.fderiv_eq (𝕜 := ℝ)]
  -- the divergence at an interior point
  have hint : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-(R + 1)) (R + 1) \ E,
      DifferentiableAt ℝ f q ∧ DifferentiableAt ℝ g q ∧ D q = fderiv ℝ F q ∧
        fderiv ℝ f q (1, 0) + fderiv ℝ g q (0, 1) = H q := by
    rintro q ⟨hq, hqE⟩
    have hn : S' ∈ 𝓝 q := inter_mem (prod_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2) univ_mem)
      (hEf.isClosed.isOpen_compl.mem_nhds hqE)
    have h2 : ContDiffAt ℝ 2 F q := hsm.contDiffAt hn
    have hev : D =ᶠ[𝓝 q] fderiv ℝ F := by
      filter_upwards [eventually_mem_nhds_iff.2 hn] with y hy using fderivWithin_of_mem_nhds hy
    have hF : HasFDerivAt F (fderiv ℝ F q) q := (h2.differentiableAt (by norm_num)).hasFDerivAt
    have hF2 : HasFDerivAt D (fderiv ℝ (fderiv ℝ F) q) q :=
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        |>.congr_of_eventuallyEq hev
    have hcomp : ∀ v : ℝ × ℝ, HasFDerivAt (fun y => (D y v).re)
        (Complex.reCLM.comp ((fderiv ℝ (fderiv ℝ F) q).flip v)) q := fun v =>
      Complex.reCLM.hasFDerivAt.comp q (by simpa using hF2.clm_apply (hasFDerivAt_const v q))
    have hρd : HasFDerivAt ρ (fderiv ℝ ρ q) q := (hρ.differentiable one_ne_zero q).hasFDerivAt
    have hf' := ((hρd.mul (Complex.imCLM.hasFDerivAt.comp q hF)).mul (hcomp (0, 1))).neg
    have hg' := (hρd.mul (Complex.imCLM.hasFDerivAt.comp q hF)).mul (hcomp (1, 0))
    refine ⟨hf'.differentiableAt, hg'.differentiableAt, hev.eq_of_nhds, ?_⟩
    rw [show fderiv ℝ f q = _ from hf'.fderiv, show fderiv ℝ g q = _ from hg'.fderiv]
    have hsym : fderiv ℝ (fderiv ℝ F) q (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ F) q (0, 1) (1, 0) :=
      h2.isSymmSndFDerivAt (by simp) _ _
    simp only [hH, hev.eq_of_nhds, add_apply, smul_apply,
      neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, hsym, Pi.mul_apply]
    ring
  -- the edges
  have hRR : -(R + 1) ≤ R + 1 := neg_le_self (add_nonneg hR zero_le_one)
  have hseg : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ t ∈ Icc (-(R + 1)) (R + 1), ((a, t) : ℝ × ℝ) ∈ K :=
    fun a ha t ht => by
      have h01 : a ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> simp
      exact ⟨⟨h01.1, ht.1⟩, h01.2, ht.2⟩
  have hedge : ∀ a : ℝ, a = 0 ∨ a = 1 →
      IntegrableOn (fun t => fderiv ℝ ρ (a, t) (0, 1) * A a t) (Ioc (-(R + 1)) (R + 1)) ∧
      ∫ t in (-(R + 1))..(R + 1), f (a, t) =
        ∫ t in Ioc (-(R + 1)) (R + 1), fderiv ℝ ρ (a, t) (0, 1) * A a t := by
    intro a ha
    have hρa : ∀ t, HasDerivAt (fun r => ρ (a, r)) (fderiv ℝ ρ (a, t) (0, 1)) t := fun t =>
      (hρ.differentiable one_ne_zero (a, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))
    have hAd : ∀ t, (a, t) ∉ E → HasDerivAt (A a) ((F (a, t)).im * (D (a, t) (0, 1)).re) t := by
      intro t ht
      refine hA a t ha ht _ ?_
      have hmem : ∀ r : ℝ, (a, r) ∉ E → ((a, r) : ℝ × ℝ) ∈ S' := fun r hr =>
        ⟨⟨by rcases ha with rfl | rfl <;> simp, mem_univ _⟩, hr⟩
      have hop : IsOpen {r : ℝ | (a, r) ∉ E} :=
        hEf.isClosed.isOpen_compl.preimage (Continuous.prodMk_right a)
      have h := ((hsm.differentiableOn (by norm_num)) _ (hmem t ht)).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt (f := fun r : ℝ => ((a, r) : ℝ × ℝ)) t
          (s := {r : ℝ | (a, r) ∉ E})
          ((hasDerivWithinAt_const t _ a).prodMk (hasDerivWithinAt_id t _)) fun r hr => hmem r hr
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt (hop.mem_nhds ht))
    have hprod : ∀ t, HasDerivAt (fun r => ρ (a, r) * A a r)
        (fderiv ℝ ρ (a, t) (0, 1) * A a t - f (a, t)) t := by
      intro t
      by_cases ht : (a, t) ∈ E
      · have h0 : (fun r => ρ (a, r) * A a r) =ᶠ[𝓝 t] fun _ => 0 := by
          have := (Continuous.prodMk_right a).continuousAt.eventually (hρE _ ht)
          filter_upwards [this] with r hr
          rw [hr]
          exact zero_mul _
        have h1 : fderiv ℝ ρ (a, t) (0, 1) * A a t - f (a, t) = 0 := by
          simp [hf, (hρE _ ht).eq_of_nhds, (hρE _ ht).fderiv_eq (𝕜 := ℝ)]
        rw [h1]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0
      · refine ((hρa t).fun_mul (hAd t ht)).congr_deriv ?_
        simp only [hf]
        ring
    have hfa : ContinuousOn (fun t => f (a, t)) (Icc (-(R + 1)) (R + 1)) :=
      hfc.comp (Continuous.prodMk_right a).continuousOn (hseg a ha)
    have hga : ContinuousOn (fun t => fderiv ℝ ρ (a, t) (0, 1) * A a t)
        (Icc (-(R + 1)) (R + 1)) := by
      refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun t => ?_)
      by_cases ht : (a, t) ∈ E
      · have h0 : (fun r => fderiv ℝ ρ (a, r) (0, 1) * A a r) =ᶠ[𝓝 t] fun _ => 0 := by
          have := (Continuous.prodMk_right a).continuousAt.eventually (hρE _ ht).eventuallyEq_nhds
          filter_upwards [this] with r hr
          simp [hr.fderiv_eq (𝕜 := ℝ)]
        exact continuousAt_const.congr h0.symm
      · exact ((hdρ _).comp (Continuous.prodMk_right a)).continuousAt.mul (hAd t ht).continuousAt
    have hi1 := (hga.integrableOn_compact isCompact_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    have hi2 := (hfa.integrableOn_compact isCompact_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    refine ⟨hi1, ?_⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(R + 1)) (b := R + 1)
      (fun t _ => hprod t) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hRR).2 (hi1.sub hi2))
    have hend : ∀ t : ℝ, R < |t| → ρ (a, t) = 0 := fun t ht => (hfar (a, t) ht).eq_of_nhds
    have hR1 : R < |R + 1| := (lt_add_one R).trans_le (le_abs_self _)
    rw [hend _ hR1, hend (-(R + 1)) (by rwa [abs_neg]), zero_mul, zero_mul, sub_zero,
      intervalIntegral.integral_of_le hRR, integral_sub hi1 hi2, sub_eq_zero] at h
    rw [intervalIntegral.integral_of_le hRR, h]
  have hae : ∀ᵐ q : ℝ × ℝ, q ∈ K → q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-(R + 1)) (R + 1) \ E := by
    have h1 : (Ioo (0 : ℝ) 1 ×ˢ Ioo (-(R + 1)) (R + 1) : Set (ℝ × ℝ)) =ᵐ[volume] K := by
      rw [hK, ← Icc_prod_Icc, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
    have h2 : volume E = 0 := Measure.volume_eq_prod ℝ ℝ ▸ hEf.measure_zero (volume.prod volume)
    filter_upwards [h1.mem_iff, measure_eq_zero_iff_ae_notMem.1 h2]
      with q hq hqE hqK using ⟨hq.2 hqK, hqE⟩
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f g
    (fderiv ℝ f) (fderiv ℝ g) ((0, -(R + 1)) : ℝ × ℝ) (1, R + 1)
    ⟨zero_le_one, neg_le_self (add_nonneg hR zero_le_one)⟩ E hEf.countable hfc hgc
    (fun q hq => (hint q hq).1.hasFDerivAt) (fun q hq => (hint q hq).2.1.hasFDerivAt)
    ((hHc.integrableOn_compact isCompact_Icc).congr ((ae_restrict_iff' measurableSet_Icc).2
      (hae.mono fun q hq hqK => (hint q (hq hqK)).2.2.2.symm)))
  have hzero : ∫ q in K, H q = ∫ t in Ioc (-(R + 1)) (R + 1),
      (fderiv ℝ ρ (1, t) (0, 1) * A 1 t - fderiv ℝ ρ (0, t) (0, 1) * A 0 t) := by
    rw [← setIntegral_congr_ae measurableSet_Icc
      (hae.mono fun q hq hqK => (hint q (hq hqK)).2.2.2), hdiv,
      integral_sub (hedge 1 (Or.inr rfl)).1 (hedge 0 (Or.inl rfl)).1]
    have hRt : ∀ s r : ℝ, R < |r| → g (s, r) = 0 := fun s r hr => by
      simp [hg, (hfar (s, r) hr).eq_of_nhds]
    have hR1 : R < |R + 1| := (lt_add_one R).trans_le (le_abs_self _)
    have hg₁ := fun s => hRt s _ hR1
    have hg₂ := fun s => hRt s (-(R + 1)) (by rwa [abs_neg])
    simp only [hg₁, hg₂, intervalIntegral.integral_zero, sub_zero, zero_add,
      (hedge 1 (Or.inr rfl)).2, (hedge 0 (Or.inl rfl)).2]
  refine Eq.trans ?_ hzero
  have hbox : Ioo (0 : ℝ) 1 ×ˢ Ioo (-(R + 1)) (R + 1) ⊆ openStrip :=
    prod_mono subset_rfl (subset_univ _)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioo.prod MeasurableSet.univ) hbox fun q hq => ?_]
  · refine (setIntegral_congr_set ?_).trans (setIntegral_congr_ae measurableSet_Icc
      (hae.mono fun q hq hqK => ?_))
    · rw [hK, ← Icc_prod_Icc, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
    · simp [hH, jacobian, partialS, partialT, (hint q (hq hqK)).2.2.1]
  · have hlt : R < |q.2| := by
      refine lt_of_lt_of_le (lt_add_one R) (not_lt.1 fun h => hq.2 ⟨hq.1.1, ?_⟩)
      exact ⟨(abs_lt.1 h).1, (abs_lt.1 h).2⟩
    simp [(hfar q hlt).eq_of_nhds, (hfar q hlt).fderiv_eq (𝕜 := ℝ)]

/-- **The integral of the Jacobian** of a function whose edges have a small primitive of the
imaginary part times the differential of the real part. -/
theorem exists_abs_integral_jacobian_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ × ℝ → ℂ} {E : Set (ℝ × ℝ)},
    E.Finite → E ⊆ {(0, 0), (1, 0)} ∪ openStrip → ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) →
    ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ) → ∀ {A : ℝ → ℝ → ℝ} {ε M : ℝ},
    (∀ a t : ℝ, a = 0 ∨ a = 1 → (a, t) ∉ E → ∀ x : ℝ,
      HasDerivAt (fun r => (F (a, r)).re) x t → HasDerivAt (A a) ((F (a, t)).im * x) t) →
    (∀ a t, |A a t| ≤ ε) → (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M) →
    ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤ →
    |∫ q in openStrip, jacobian F q| ≤ C * ε := by
  obtain ⟨V, hV⟩ := exists_isCutoff
  refine ⟨2 * V, by positivity, fun {F E} hEf hEO hc hsm {A ε M} hA hε hM hfin => ?_⟩
  obtain ⟨ρ, hρ, hρR⟩ := hV E hEf hEO
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨by simp, mem_univ _⟩)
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
  -- the bound for one cut-off
  have hbound : ∀ᶠ n in atTop, ‖∫ q in openStrip, ρ n q * jacobian F q‖ₑ ≤
      2 * V * ENNReal.ofReal ε + ∫⁻ q in openStrip, ‖fderiv ℝ (ρ n) q‖ₑ * g q := by
    filter_upwards [hρ.edge_le 0 (Or.inl rfl), hρ.edge_le 1 (Or.inr rfl),
      hlim.eventually_lt_const ENNReal.zero_lt_top] with n h0 h1 hfin'
    obtain ⟨R, hR, hR'⟩ := hρR n
    have hst := integral_cutoff_jacobian_of_primitive hEf hc hsm hA (hρ.contDiff n) hR hR'
      (hρ.eq_zero n)
    have hSm : MeasurableSet openStrip := measurableSet_Ioo.prod MeasurableSet.univ
    have hρj : IntegrableOn (fun q => ρ n q * jacobian F q) openStrip :=
      hjac.bdd_mul (hρ.contDiff n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hρ.mem_Icc n q).1]; exact (hρ.mem_Icc n q).2)
    have hle : ∫⁻ q in openStrip, ‖G n q‖ₑ ≤ ∫⁻ q in openStrip, ‖fderiv ℝ (ρ n) q‖ₑ * g q :=
      setLIntegral_mono' hSm (hGle n)
    have hGi : IntegrableOn (G n) openStrip := by
      refine ⟨AEStronglyMeasurable.sub ?_ ?_, hle.trans_lt hfin'⟩ <;>
        exact (((((hρ.contDiff n).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).aestronglyMeasurable.mul
            ((Complex.continuous_im.comp_continuousOn (hc.mono (prod_mono Ioo_subset_Icc_self
              subset_rfl))).aestronglyMeasurable hSm)).mul (hre _).aestronglyMeasurable)
    rw [integral_add hρj hGi, ← eq_sub_iff_add_eq] at hst
    rw [hst]
    refine (enorm_sub_le (a := _) (b := _)).trans (add_le_add ?_
      ((enorm_integral_le_lintegral_enorm _).trans hle))
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hm : ∀ a, Measurable fun t => ‖fderiv ℝ (ρ n) (a, t)‖ₑ := fun a =>
      (measurable_enorm_fderiv (hρ.contDiff n)).comp measurable_prodMk_left
    have hde : ∀ a t, ‖fderiv ℝ (ρ n) (a, t) (0, 1) * A a t‖ₑ ≤
        ENNReal.ofReal ε * ‖fderiv ℝ (ρ n) (a, t)‖ₑ := fun a t => by
      rw [enorm_mul, mul_comm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hε a t))
        (ENNReal.ofReal_le_ofReal (hd n _ _ (by simp [Prod.norm_def])))
    calc _ ≤ ∫⁻ t, (ENNReal.ofReal ε * ‖fderiv ℝ (ρ n) (1, t)‖ₑ +
          ENNReal.ofReal ε * ‖fderiv ℝ (ρ n) (0, t)‖ₑ) :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t =>
            (enorm_sub_le (a := _) (b := _)).trans (add_le_add (hde 1 t) (hde 0 t)))
      _ = ENNReal.ofReal ε * (∫⁻ t, ‖fderiv ℝ (ρ n) (1, t)‖ₑ) +
          ENNReal.ofReal ε * (∫⁻ t, ‖fderiv ℝ (ρ n) (0, t)‖ₑ) := by
          rw [lintegral_add_left ((hm 1).const_mul _), lintegral_const_mul _ (hm 1),
            lintegral_const_mul _ (hm 0)]
      _ ≤ ENNReal.ofReal ε * V + ENNReal.ofReal ε * V :=
          add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h0 _)
      _ = _ := by ring
  have hlast := le_of_tendsto_of_tendsto (hconv.enorm) (hlim.const_add _) hbound
  rw [add_zero, ← ofReal_norm, Real.norm_eq_abs] at hlast
  have h2 : 2 * (V : ℝ≥0∞) * ENNReal.ofReal ε = ENNReal.ofReal (2 * V * ε) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two]
    simp
  rw [h2] at hlast
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlast

/-- **The Dirichlet integral** of a function whose edges have a small primitive of the imaginary
part times the differential of the real part is at most the square integral of `∂F/∂s + i ∂F/∂t` and
a small error. -/
theorem exists_dirichlet_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℝ × ℝ → ℂ} {E : Set (ℝ × ℝ)},
    E.Finite → E ⊆ {(0, 0), (1, 0)} ∪ openStrip → ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) →
    ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ) → ∀ {A : ℝ → ℝ → ℝ} {ε M : ℝ},
    (∀ a t : ℝ, a = 0 ∨ a = 1 → (a, t) ∉ E → ∀ x : ℝ,
      HasDerivAt (fun r => (F (a, r)).re) x t → HasDerivAt (A a) ((F (a, t)).im * x) t) →
    (∀ a t, |A a t| ≤ ε) → (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M) →
    ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤ →
    ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≤
      (∫⁻ q in openStrip, ENNReal.ofReal (‖partialS F q + Complex.I * partialT F q‖ ^ 2)) +
        ENNReal.ofReal (C * ε) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_jacobian_le
  refine ⟨2 * C, by positivity, fun {F E} hEf hEO hc hsm {A ε M} hA hε hM hfin => ?_⟩
  have hj := hC hEf hEO hc hsm hA hε hM hfin
  have hG := integrableOn_sqLength hfin
  have hre := fun v => Complex.measurable_re.comp (measurable_partial F v)
  have him := fun v => Complex.measurable_im.comp (measurable_partial F v)
  have hJ : IntegrableOn (jacobian F) openStrip := hG.mono'
    (((hre _).mul (him _)).sub ((hre _).mul (him _))).aestronglyMeasurable
    (Eventually.of_forall (abs_jacobian_le F))
  have hd : IntegrableOn (fun q => sqLength F q - 2 * jacobian F q) openStrip :=
    hG.sub (hJ.const_mul 2)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 0)
  simp only [norm_sq_dbar]
  rw [← ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall (sqLength_nonneg F)),
    ← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun q =>
      (sq_nonneg _).trans_eq (norm_sq_dbar F q)), ← ENNReal.ofReal_add
      (integral_nonneg fun q => (sq_nonneg _).trans_eq (norm_sq_dbar F q)) (by positivity),
    integral_sub hG (hJ.const_mul 2), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [(abs_le.1 hj).2]

end FurtherProofs.NeckTriangles
