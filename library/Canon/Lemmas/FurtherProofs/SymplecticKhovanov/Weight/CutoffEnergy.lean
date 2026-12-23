/-
The energy of a strip where a cut-off function is one is bounded by the variation of the cut-off.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Planar.StripEnergy
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Cutoffs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PartBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Energy with a cut-off

Let a solution of Floer's equation be defined on a part of the strip, with values in a compact set
on which the structure is tamed by an exact form, and with exact boundary conditions.  For a cut-off
function with compact support in this part, the energy with the square of the cut-off as weight is
bounded by the integral of the squared gradient of the cut-off and its variation along the edges.
Nothing is assumed about the ends of the solution.

## Main results

* `SeidelSmith.IsTamedOn.lintegral_cutoff_le`: the bound for one solution.
* `SeidelSmith.exists_cutoff_energy_le`: the bound, with one constant for all solutions.
-/

open Set Filter MeasureTheory Metric HeegaardFloer FloerAnalysis FloerAnalysis.Cutoff
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : W → W →L[ℝ] ℝ} {B C M : ℝ}
  {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → W} {χ : ℝ × ℝ → ℝ}

/-- **The edges.**  Where the form is the differential of `g`, bounded by `G`, the edge contributes
at most the variation of the cut-off along it. -/
theorem abs_integral_edge_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hD : IsOpen D)
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ ∩ D)) (hθ : ContDiff ℝ 1 θ) {g : W → ℝ}
    (hg : ContDiff ℝ 1 g)
    (hug : ∀ t, (σ, t) ∈ D → θ (u (σ, t)) (stripDeriv u (0, 1) (σ, t)) =
      fderiv ℝ g (u (σ, t)) (stripDeriv u (0, 1) (σ, t))) {G : ℝ}
    (hG : ∀ t, (σ, t) ∈ D → |g (u (σ, t))| ≤ G) (hχ : ContDiff ℝ 1 χ) {L : ℝ}
    (hL : ∀ z, L ≤ |z.2| → χ z = 0)
    (hχD : tsupport χ ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ D) (hχ1 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    |∫ t, χ (σ, t) ^ 2 * θ (u (σ, t)) (stripDeriv u (0, 1) (σ, t))| ≤
      2 * G * ∫ t, |fderiv ℝ χ (σ, t) (0, 1)| := by
  have hline : Continuous fun t : ℝ => ((σ, t) : ℝ × ℝ) := by fun_prop
  set S : Set ℝ := (fun t => ((σ, t) : ℝ × ℝ)) ⁻¹' tsupport χ with hS
  have hSc : IsCompact S := by
    refine isCompact_of_isClosed_isBounded ((isClosed_tsupport χ).preimage hline)
      ((isBounded_Icc (-L) L).subset fun t ht => ?_)
    have h1 : tsupport χ ⊆ {z | |z.2| ≤ L} :=
      closure_minimal (fun z hz => (not_le.1 (mt (hL z) hz)).le)
        (isClosed_le continuous_snd.abs continuous_const)
    exact abs_le.1 (h1 ht)
  have hSD : S ⊆ (fun t => ((σ, t) : ℝ × ℝ)) ⁻¹' D := fun t ht => hχD ⟨ht, hσ, mem_univ _⟩
  have hDo : IsOpen ((fun t => ((σ, t) : ℝ × ℝ)) ⁻¹' D) := hD.preimage hline
  have hχ0 : ∀ t ∉ S, χ (σ, t) = 0 := fun t ht => image_eq_zero_of_notMem_tsupport ht
  have hdχ0 : ∀ t ∉ S, fderiv ℝ χ (σ, t) (0, 1) = 0 := fun t ht => by
    rw [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ χ)
      fun h => ht (tsupport_fderiv_subset ℝ h)]
    rfl
  -- functions that vanish off the support
  have key {f : ℝ → ℝ} (hf : ContinuousOn f ((fun t => ((σ, t) : ℝ × ℝ)) ⁻¹' D))
      (hf0 : ∀ t ∉ S, f t = 0) : Integrable f := by
    have hsub : tsupport f ⊆ S := closure_minimal (fun t ht => by
      by_contra h
      exact ht (hf0 t h)) hSc.isClosed
    exact (hf.continuous_of_tsupport_subset hDo (hsub.trans hSD)).integrable_of_hasCompactSupport
      (hSc.of_isClosed_subset (isClosed_tsupport f) hsub)
  have huc : ContinuousOn (fun t => u (σ, t)) ((fun t => ((σ, t) : ℝ × ℝ)) ⁻¹' D) :=
    hu.continuousOn.comp hline.continuousOn fun t ht => ⟨⟨hσ, mem_univ _⟩, ht⟩
  have hsc : ContinuousOn (fun t => stripDeriv u (0, 1) (σ, t))
      ((fun t => ((σ, t) : ℝ × ℝ)) ⁻¹' D) :=
    (continuousOn_stripDeriv_inter hD hu _).comp hline.continuousOn fun t ht =>
      ⟨⟨hσ, mem_univ _⟩, ht⟩
  have hχc : Continuous fun t => χ (σ, t) := hχ.continuous.comp hline
  have hdχ : Continuous fun t => fderiv ℝ χ (σ, t) (0, 1) :=
    ((hχ.continuous_fderiv one_ne_zero).comp hline).clm_apply continuous_const
  have hgc := hg.continuous.comp_continuousOn huc
  have h1 := key (f := fun t => 2 * χ (σ, t) * fderiv ℝ χ (σ, t) (0, 1) * g (u (σ, t)))
    (((continuous_const.mul hχc).mul hdχ).continuousOn.mul hgc) fun t ht => by simp [hχ0 t ht]
  have h2 := key (f := fun t => χ (σ, t) ^ 2 * θ (u (σ, t)) (stripDeriv u (0, 1) (σ, t)))
    ((hχc.pow 2).continuousOn.mul ((hθ.continuous.comp_continuousOn huc).clm_apply hsc))
    fun t ht => by simp [hχ0 t ht]
  have h3 := key (f := fun t => χ (σ, t) ^ 2 * g (u (σ, t))) ((hχc.pow 2).continuousOn.mul hgc)
    fun t ht => by simp [hχ0 t ht]
  have hder : ∀ t, HasDerivAt (fun t => χ (σ, t) ^ 2 * g (u (σ, t)))
      (2 * χ (σ, t) * fderiv ℝ χ (σ, t) (0, 1) * g (u (σ, t)) +
        χ (σ, t) ^ 2 * θ (u (σ, t)) (stripDeriv u (0, 1) (σ, t))) t := fun t => by
    have hc : HasDerivAt (fun t' : ℝ => ((σ, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t σ).prodMk (hasDerivAt_id t)
    by_cases ht : t ∈ S
    · have hmem : ((σ, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hσ, mem_univ _⟩
      have hd : DifferentiableWithinAt ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) (σ, t) := by
        rw [← differentiableWithinAt_inter (hD.mem_nhds (hSD ht))]
        exact hu.differentiableOn (by norm_num) _ ⟨hmem, hSD ht⟩
      have h4 : HasDerivAt (fun t => u (σ, t)) (stripDeriv u (0, 1) (σ, t)) t :=
        (hd.hasFDerivWithinAt.comp_hasDerivWithinAt t (hc.hasDerivWithinAt (s := univ))
          fun t' _ => mk_mem_prod hσ (mem_univ _)).hasDerivAt univ_mem
      have h5 := ((hg.differentiable one_ne_zero) (u (σ, t))).hasFDerivAt.comp_hasDerivAt t h4
      have h6 := ((hχ.differentiable one_ne_zero) (σ, t)).hasFDerivAt.comp_hasDerivAt t hc
      refine ((h6.fun_pow 2).mul h5).congr_deriv ?_
      rw [hug t (hSD ht)]
      simp
    · have h4 : (fun t => χ (σ, t) ^ 2 * g (u (σ, t))) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds ht] with t' ht'
        simp [hχ0 t' ht']
      simpa [hχ0 t ht] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h4
  have h4 := integral_eq_zero_of_hasDerivAt_of_integrable hder (h1.add h2) h3
  rw [integral_add h1 h2] at h4
  rw [eq_neg_of_add_eq_zero_right h4, abs_neg, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono h1.abs
    ((key hdχ.continuousOn hdχ0).abs.const_mul _) fun t => ?_)
  by_cases ht : t ∈ S
  · have h5 := hχ1 (σ, t)
    simp only [abs_mul, abs_two, abs_of_nonneg h5.1]
    have h6 := hG t (hSD ht)
    have h7 : χ (σ, t) * |fderiv ℝ χ (σ, t) (0, 1)| ≤ |fderiv ℝ χ (σ, t) (0, 1)| :=
      mul_le_of_le_one_left (abs_nonneg _) h5.2
    calc 2 * χ (σ, t) * |fderiv ℝ χ (σ, t) (0, 1)| * |g (u (σ, t))|
        = 2 * |g (u (σ, t))| * (χ (σ, t) * |fderiv ℝ χ (σ, t) (0, 1)|) := by ring
      _ ≤ 2 * G * |fderiv ℝ χ (σ, t) (0, 1)| := by
          have := abs_nonneg (g (u (σ, t)))
          have := mul_nonneg h5.1 (abs_nonneg (fderiv ℝ χ (σ, t) (0, 1)))
          gcongr
          linarith
  · simp [hχ0 t ht, hdχ0 t ht]

/-- **The estimate for a tamed map.** -/
theorem IsTamedOn.lintegral_cutoff_le (h : IsTamedOn θ B C D u) (hD : IsOpen D)
    (hθ : ContDiff ℝ 1 θ) (hB : 0 < B) (hC : 0 < C) (hχ : ContDiff ℝ 1 χ) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ z, L ≤ |z.2| → χ z = 0)
    (hχD : tsupport χ ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ D) (hχ1 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal
        (χ z ^ 2 * curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z)) ≤
      ENNReal.ofReal (8 * (B ^ 2 * C) * (∫ z in Icc (0, -L) (1, L), gradSq χ z) +
        2 * ((∫ t, χ (1, t) ^ 2 * θ (u (1, t)) (stripDeriv u (0, 1) (1, t))) -
          ∫ t, χ (0, t) ^ 2 * θ (u (0, t)) (stripDeriv u (0, 1) (0, t)))) := by
  have hsub : tsupport χ ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ Icc (0 : ℝ) 1 ×ˢ univ ∩ D :=
    fun z hz => ⟨hz.2, hχD hz⟩
  have hθu : ContinuousOn (fun z => θ (u z)) (Icc (0 : ℝ) 1 ×ˢ univ ∩ D) :=
    hθ.continuous.comp_continuousOn h.contDiffOn.continuousOn
  have hc (ξ : ℝ × ℝ) := (hθu.clm_apply (continuousOn_stripDeriv_inter hD h.contDiffOn ξ)).mono hsub
  have hsq (ξ : ℝ × ℝ) (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D) :
      θ (u z) (stripDeriv u ξ z) ^ 2 ≤ B ^ 2 * ‖stripDeriv u ξ z‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (((θ (u z)).le_opNorm _).trans ?_) 2
    exact mul_le_mul_of_nonneg_right (h.norm_le z hz) (norm_nonneg _)
  have hbd (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D) := h.sq_add_sq_le hD hθ hz
  have hnn (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D) :
      0 ≤ curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z) :=
    nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ _).trans (hbd z hz)) hC
  have hmain := BorderedFloer.Isotopy.StripEnergy.lintegral_sq_mul_le (χ := χ) (L := L)
    (K := B ^ 2 * C) (A := 0)
    (e := fun z => curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z)) (w := fun _ => 0)
    (P := fun z => θ (u z) (stripDeriv u (1, 0) z)) (Q := fun z => θ (u z) (stripDeriv u (0, 1) z))
    hχ hL0 hL hχ1 (by positivity) le_rfl (hc _) (hc _)
    ((continuousOn_curl_inter hD hθ h.contDiffOn).mono hsub)
    (fun p hp hp1 => by
      have hpD : p ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D := hsub ⟨hp, Ioo_subset_Icc_self hp1, mem_univ _⟩
      have hp2 : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hp1, mem_univ _⟩
      obtain ⟨h1, h2⟩ := curl_eq_of_contDiffAt (hθ.differentiable one_ne_zero)
        (h.contDiffOn.contDiffAt (inter_mem (Icc_prod_univ_mem_nhds hp2) (hD.mem_nhds hpD.2))) hp2
      exact ⟨h1 _, h1 _, h2⟩)
    measurable_const (fun _ => le_rfl) (by simp) (fun p hp => by simpa using hnn p (hsub hp))
    (fun p hp => (hsq _ p (hsub hp)).trans (by
      rw [add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hbd p (hsub hp), sq_nonneg ‖stripDeriv u (0, 1) p‖]) (sq_nonneg B)))
    fun p hp => (hsq _ p (hsub hp)).trans (by
      rw [add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hbd p (hsub hp), sq_nonneg ‖stripDeriv u (1, 0) p‖]) (sq_nonneg B))
  simpa using hmain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → W}
  {T₀ T₁ K : Set X}

/-- **Energy with a cut-off.**  The energy with the square of a cut-off function as weight is
bounded by the variation of this function, with one constant for all solutions with values in a
compact set, all structures that are tamed there with one constant, and all parts of the strip. -/
theorem exists_cutoff_energy_le (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hθ : ContDiff ℝ 1 θ)
    {g₀ g₁ : W → ℝ} (hg₀ : ContDiff ℝ 1 g₀) (hg₁ : ContDiff ℝ 1 g₁)
    (h₀ : IsPrimitiveOn θ g₀ (e '' T₀)) (h₁ : IsPrimitiveOn θ g₁ (e '' T₁)) (hK : IsCompact K)
    (hC : 0 < C) : ∃ A : ℝ, 0 ≤ A ∧
      ∀ {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
        {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {χ : ℝ × ℝ → ℝ} {M : ℝ≥0∞} {L : ℝ},
        IsStripSolution T₀ T₁ J D v →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
          J z (v z) (J z (v z) a) = -a) →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, v z ∈ K) →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
          ‖derivAt e (v z) a‖ ^ 2 ≤ C * taming e θ (J z (v z)) a) →
        IsCutoff M χ → (∀ z, L ≤ |z.2| → χ z = 0) →
        tsupport χ ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ D →
        ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (χ z ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2) ≤
          ENNReal.ofReal A * M := by
  have hbd (f : W → ℝ) (hf : Continuous f) : ∃ B, ∀ x ∈ K, |f (e x)| ≤ B :=
    hK.exists_bound_of_continuousOn (hf.comp he.continuous).continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hθ.continuous.comp he.continuous).continuousOn
  obtain ⟨G₀, hG₀⟩ := hbd g₀ hg₀.continuous
  obtain ⟨G₁, hG₁⟩ := hbd g₁ hg₁.continuous
  set B' := max B 1
  set G := max 0 (max G₀ G₁)
  have hB' : 0 < B' := lt_max_of_lt_right one_pos
  have hG : 0 ≤ G := le_max_left _ _
  refine ⟨4 * C * (8 * (B' ^ 2 * (2 * C)) + 8 * G), by positivity,
    fun {J D v χ M L} hv hsq hvK hCJ hχ hL hχD => ?_⟩
  have ht := isTamedOn_of_solution he hv hsq
    (fun z hz => (hB _ (hvK z hz)).trans (le_max_left B 1)) hCJ
  set L' := max L 1
  have hL0 : 0 < L' := lt_max_of_lt_right one_pos
  have hL' (z : ℝ × ℝ) (hz : L' ≤ |z.2|) : χ z = 0 := hL z ((le_max_left _ _).trans hz)
  have hmain := ht.lintegral_cutoff_le hv.isOpen hθ hB' (by positivity) hχ.contDiff hL0 hL' hχD
    hχ.mem_Icc
  -- the integrals of the cut-off
  have hint {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
      ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    by_cases hi : Integrable f μ
    · exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)).le
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  have hbox : Icc ((0 : ℝ), -L') ((1 : ℝ), L') ⊆ Icc (0 : ℝ) 1 ×ˢ univ := fun p hp =>
    ⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩
  have hM : ENNReal.ofReal (∫ z in Icc (0, -L') (1, L'), gradSq χ z) ≤ M :=
    ((hint (gradSq_nonneg χ)).trans (lintegral_mono_set hbox)).trans hχ.lintegral_le
  have hMe (σ : ℝ) (hσ : σ ∈ ({0, 1} : Set ℝ)) :
      ENNReal.ofReal (∫ t, |fderiv ℝ χ (σ, t) (0, 1)|) ≤ M :=
    (hint fun t => abs_nonneg _).trans (hχ.edge_le σ hσ)
  have hedge {σ : ℝ} {T : Set X} {g : W → ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hg : ContDiff ℝ 1 g)
      (hT : ∀ t, (σ, t) ∈ D → v (σ, t) ∈ T) (hgT : IsPrimitiveOn θ g (e '' T))
      (hgG : ∀ x ∈ K, |g (e x)| ≤ G) :=
    abs_integral_edge_le hσ hv.isOpen ht.contDiffOn hθ hg (fun t htD =>
      hgT _ (mem_image_of_mem e (hT t htD)) _ (stripDeriv_mem_tangentConeAt_inter hσ hv.isOpen
        ht.contDiffOn (fun t' h' => mem_image_of_mem e (hT t' h')) htD))
      (fun t htD => hgG _ (hvK _ ⟨⟨hσ, mem_univ _⟩, htD⟩)) hχ.contDiff hL' hχD hχ.mem_Icc
  have he₀ := hedge (by simp) hg₀ hv.edge_zero h₀ fun x hx =>
    (hG₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have he₁ := hedge (by simp) hg₁ hv.edge_one h₁ fun x hx =>
    (hG₁ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM₀ := hMe 0 (by simp)
  have hM₁ := hMe 1 (by simp)
  set a := ∫ z in Icc (0, -L') (1, L'), gradSq χ z
  set b₀ := ∫ t, |fderiv ℝ χ (0, t) (0, 1)|
  set b₁ := ∫ t, |fderiv ℝ χ (1, t) (0, 1)|
  have ha : 0 ≤ a := integral_nonneg (gradSq_nonneg χ)
  have hb₀ : 0 ≤ b₀ := integral_nonneg fun t => abs_nonneg _
  have hb₁ : 0 ≤ b₁ := integral_nonneg fun t => abs_nonneg _
  have hsum : ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (χ z ^ 2 * curl θ ((e ∘ v) z)
      (stripDeriv (e ∘ v) (1, 0) z) (stripDeriv (e ∘ v) (0, 1) z)) ≤
        ENNReal.ofReal (8 * (B' ^ 2 * (2 * C)) + 8 * G) * M := by
    refine hmain.trans ((ENNReal.ofReal_le_ofReal (q := 8 * (B' ^ 2 * (2 * C)) * a +
      (4 * G * b₁ + 4 * G * b₀)) (by linarith [(abs_le.1 he₀).1, (abs_le.1 he₁).2])).trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 4 * G)
      (by positivity), ENNReal.ofReal_mul (p := 4 * G) (by positivity),
      show 8 * (B' ^ 2 * (2 * C)) + 8 * G = 8 * (B' ^ 2 * (2 * C)) + (4 * G + 4 * G) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (p := 4 * G) (by positivity) (by positivity), add_mul, add_mul]
    gcongr
  -- the energy
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := measurableSet_Ioo.prod .univ
  calc ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (χ z ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2)
      ≤ ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (4 * C) * ENNReal.ofReal
          (χ z ^ 2 * curl θ ((e ∘ v) z) (stripDeriv (e ∘ v) (1, 0) z)
            (stripDeriv (e ∘ v) (0, 1) z)) := setLIntegral_mono' hmeas fun z hz => by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hz0 : χ z = 0
        · simp [hz0]
        have hzD : z ∈ D := hχD ⟨subset_tsupport _ hz0, Ioo_subset_Icc_self hz.1, mem_univ _⟩
        have h2 := ht.tamed z ⟨hz, hzD⟩
        have h3 := sq_norm_le_of_plane (fderiv ℝ (e ∘ v) z)
        rw [stripDeriv_eq hz, stripDeriv_eq hz]
        have h4 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 two_pos.le))
          (sq_nonneg (χ z))
        linarith
    _ = ENNReal.ofReal (4 * C) * ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal
          (χ z ^ 2 * curl θ ((e ∘ v) z) (stripDeriv (e ∘ v) (1, 0) z)
            (stripDeriv (e ∘ v) (0, 1) z)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 * C) * (ENNReal.ofReal (8 * (B' ^ 2 * (2 * C)) + 8 * G) * M) := by
        gcongr
        exact (lintegral_mono_set (prod_mono Ioo_subset_Icc_self subset_rfl)).trans hsum
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end SeidelSmith
