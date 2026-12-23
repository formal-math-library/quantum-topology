import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Geometry.Manifold.QuotientManifold
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Geometry.Manifold.Submersion

/-!
# Submersions and quotient manifolds

Between finite-dimensional real manifolds without boundary a smooth map with surjective
differentials is a submersion in the sense of Mathlib: it is a linear projection in suitable
charts.  The charts come from the inverse function theorem, applied to the map completed by a
linear projection onto the kernel of its derivative.

## Main results

* `FurtherNotions.MathlibLinks.isSubmersion_iff_surjective_mfderiv`: the submersion criterion.
* `FurtherNotions.MathlibLinks.isQuotientManifold_iff`: the quotient manifolds are the targets of the
  surjective submersions.
* `FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff`: the submanifolds without boundary are the
  smooth embeddings.
-/

open Set Function
open scoped Topology ContDiff Manifold

namespace FurtherNotions.MathlibLinks

section Converse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E'' N] {n : ℕ∞ω}

/-- The differential of a submersion at a point is surjective. -/
theorem surjective_mfderiv [IsManifold 𝓘(𝕜, E) n M]
    [IsManifold 𝓘(𝕜, E'') n N] (hn : n ≠ 0) {f : M → N} {x : M}
    (h : Manifold.IsSubmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E'') n f x) :
    Surjective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) := by
  have h1 : (1 : ℕ∞ω) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have hx : x ∈ h.domChart.source := h.mem_domChart_source
  have hφm : h.domChart ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1 h.domChart_mem_maximalAtlas
  have hψm : h.codChart ∈ IsManifold.maximalAtlas 𝓘(𝕜, E'') 1 N :=
    IsManifold.maximalAtlas_subset_of_le h1 h.codChart_mem_maximalAtlas
  have hφd : h.domChart.MDifferentiable 𝓘(𝕜, E) 𝓘(𝕜, E) :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas hφm hy).mdifferentiableWithinAt⟩
  have hψd : h.codChart.MDifferentiable 𝓘(𝕜, E'') 𝓘(𝕜, E'') :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas hψm hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas hψm hy).mdifferentiableWithinAt⟩
  have hfd : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E'') f x := h.contMDiffAt.mdifferentiableAt hn
  let pr : E →L[𝕜] E'' := (ContinuousLinearMap.fst 𝕜 E'' F).comp (h.equiv : E →L[𝕜] E'' × F)
  have hpr : Surjective pr := fun v => ⟨h.equiv.symm (v, 0), by simp [pr]⟩
  have heq : (h.codChart ∘ f) =ᶠ[𝓝 x] (pr ∘ h.domChart) := by
    filter_upwards [h.domChart.open_source.mem_nhds hx] with y hy
    have hu : h.domChart y ∈ (h.domChart.extend 𝓘(𝕜, E)).target := by
      simpa using h.domChart.map_source hy
    have := h.writtenInCharts hu
    have hy' : h.domChart.symm (h.domChart y) = y := h.domChart.left_inv hy
    simpa [pr, hy'] using this
  have hcomp1 : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (h.codChart ∘ f) x =
      (mfderiv 𝓘(𝕜, E'') 𝓘(𝕜, E'') h.codChart (f x)).comp (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') f x) :=
    mfderiv_comp x (hψd.mdifferentiableAt h.mem_codChart_source) hfd
  have hcomp2 : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (pr ∘ h.domChart) x =
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') pr (h.domChart x)).comp
        (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) h.domChart x) :=
    mfderiv_comp x (pr.contMDiff.mdifferentiableAt (n := 1) one_ne_zero)
      (hφd.mdifferentiableAt hx)
  have hprf : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') pr (h.domChart x) = pr := by
    rw [mfderiv_eq_fderiv]; exact pr.fderiv
  intro w
  obtain ⟨u, hu⟩ := hpr (mfderiv 𝓘(𝕜, E'') 𝓘(𝕜, E'') h.codChart (f x) w)
  obtain ⟨v, hv⟩ := hφd.mfderiv_surjective hx u
  refine ⟨v, hψd.mfderiv_injective h.mem_codChart_source ?_⟩
  have key := DFunLike.congr_fun (hcomp1.symm.trans (heq.mfderiv_eq.trans hcomp2)) v
  rw [hprf] at key
  refine key.trans ?_
  rw [← hu, ← hv]
  rfl

end Converse

variable {E E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']

/-- A map with surjective derivative at a point becomes a linear projection after a local change
of coordinates in the domain. -/
theorem exists_projection {n : ℕ∞ω} (hn : n ≠ 0) {g : E → E''} {U : Set E} (hU : IsOpen U)
    {a : E} (ha : a ∈ U) (hg : ContDiffOn ℝ n g U) (hsurj : Surjective (fderiv ℝ g a)) :
    ∃ (L : E ≃L[ℝ] E'' × (fderiv ℝ g a).ker) (Θ : OpenPartialHomeomorph E E),
      a ∈ Θ.source ∧ Θ.source ⊆ U ∧ ContDiffOn ℝ n Θ Θ.source ∧
        ContDiffOn ℝ n Θ.symm Θ.target ∧ ∀ u ∈ Θ.source, (L (Θ u)).1 = g u := by
  classical
  set A : E →L[ℝ] E'' := fderiv ℝ g a with hA
  obtain ⟨P, hP⟩ := A.ker_closedComplemented_of_finiteDimensional_range
  have hPr : P.range = ⊤ := LinearMap.range_eq_top.2 fun y => ⟨y, hP y⟩
  have hAr : A.range = ⊤ := LinearMap.range_eq_top.2 hsurj
  let L : E ≃L[ℝ] E'' × A.ker :=
    A.equivProdOfSurjectiveOfIsCompl P hAr hPr (LinearMap.isCompl_of_proj hP)
  let G : E → E'' × A.ker := fun u => (g u, P u)
  have hG : ContDiffOn ℝ n G U := hg.prodMk P.contDiff.contDiffOn
  have hGd : HasFDerivAt G (L : E →L[ℝ] E'' × A.ker) a :=
    ((hg.contDiffAt (hU.mem_nhds ha)).differentiableAt hn).hasFDerivAt.prodMk P.hasFDerivAt
  have hGa : ContDiffAt ℝ n G a := hG.contDiffAt (hU.mem_nhds ha)
  let Γ₀ : OpenPartialHomeomorph E (E'' × A.ker) := hGa.toOpenPartialHomeomorph G hGd hn
  let W : Set E := Γ₀.source ∩ (U ∩
    (fderiv ℝ G) ⁻¹' range ((↑) : (E ≃L[ℝ] E'' × A.ker) → E →L[ℝ] E'' × A.ker))
  have hWopen : IsOpen W :=
    Γ₀.open_source.inter ((hG.continuousOn_fderiv_of_isOpen hU
      (ENat.one_le_iff_ne_zero_withTop.mpr hn)).isOpen_inter_preimage hU
        ContinuousLinearEquiv.isOpen)
  have haW : a ∈ W :=
    ⟨hGa.mem_toOpenPartialHomeomorph_source hGd hn, ha, L, hGd.fderiv.symm⟩
  let Γ : OpenPartialHomeomorph E (E'' × A.ker) := Γ₀.restrOpen W hWopen
  have hΓsrc : Γ.source = W := by
    simp only [Γ, OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr inter_subset_left
  have hΓcoe : (Γ : E → E'' × A.ker) = G := rfl
  have hΓsymm : ContDiffOn ℝ n Γ.symm Γ.target := by
    intro y hy
    have hy' : Γ.symm y ∈ W := hΓsrc ▸ Γ.map_target hy
    obtain ⟨f', hf'⟩ := hy'.2.2
    have hd : HasFDerivAt Γ (f' : E →L[ℝ] E'' × A.ker) (Γ.symm y) := by
      rw [hf']
      exact ((hG.contDiffAt (hU.mem_nhds hy'.2.1)).differentiableAt hn).hasFDerivAt
    exact (Γ.contDiffAt_symm hy hd (hG.contDiffAt (hU.mem_nhds hy'.2.1))).contDiffWithinAt
  let Θ : OpenPartialHomeomorph E E := Γ.trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hΘs : Θ.source = W := by simp [Θ, hΓsrc]
  refine ⟨L, Θ, hΘs ▸ haW, hΘs ▸ fun u hu => hu.2.1, ?_, ?_, fun u _ => ?_⟩
  · rw [hΘs]
    exact L.symm.contDiff.comp_contDiffOn (hG.mono fun u hu => hu.2.1)
  · refine hΓsymm.comp L.contDiff.contDiffOn fun z hz => ?_
    simpa [Θ] using hz
  · change (L (L.symm (G u))).1 = g u
    rw [L.apply_symm_apply]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E'' N]

/-- **Submersion criterion at a point.**  A map that is smooth near a point, with surjective
differential there, is a submersion at this point, with any complement of the right dimension. -/
theorem isSubmersionAtOfComplement_of_surjective_mfderiv {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E'') n N] (hn : n ≠ 0)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ E'' + Module.finrank ℝ F = Module.finrank ℝ E)
    {f : M → N} {x : M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E'') n f)
    (hsurj : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x)) :
    Manifold.IsSubmersionAtOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, E'') n f x := by
  set φ₀ := chartAt E x with hφ₀
  set ψ₀ := chartAt E'' (f x) with hψ₀
  let U₀ : Set M := φ₀.source ∩ f ⁻¹' ψ₀.source
  have hU₀ : IsOpen U₀ := φ₀.open_source.inter (ψ₀.open_source.preimage hf.continuous)
  have hxU₀ : x ∈ U₀ := ⟨mem_chart_source E x, mem_chart_source E'' (f x)⟩
  let U : Set E := φ₀.target ∩ φ₀.symm ⁻¹' U₀
  have hU : IsOpen U := φ₀.isOpen_inter_preimage_symm hU₀
  have haU : φ₀ x ∈ U := ⟨φ₀.map_source (mem_chart_source E x), by
    simpa [φ₀.left_inv (mem_chart_source E x)] using hxU₀⟩
  let g : E → E'' := ψ₀ ∘ f ∘ φ₀.symm
  have hg : ContDiffOn ℝ n g U := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n φ₀.symm U :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)).mono inter_subset_left
    exact (contMDiffOn_chart (I := 𝓘(ℝ, E'')) (x := f x)).comp (hf.comp_contMDiffOn h1)
      fun u hu => hu.2.2
  have hgs : Surjective (fderiv ℝ g (φ₀ x)) := by
    rw [Manifold.mfderiv_eq_fderiv_chart (hf.contMDiffAt.mdifferentiableAt hn)] at hsurj
    exact hsurj
  obtain ⟨L, Θ, haΘ, hΘU, hΘ, hΘs, hL⟩ := exists_projection hn hU haU hg hgs
  let φ : OpenPartialHomeomorph M E := φ₀.trans Θ
  have hxφ : x ∈ φ.source := by
    simp only [φ, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source E x, haΘ⟩
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_iff_contDiffOn.mpr hΘ).comp
        ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x)).mono (by
          simp only [φ, OpenPartialHomeomorph.trans_source]; exact inter_subset_left)) (by
        simp only [φ, OpenPartialHomeomorph.trans_source]; exact fun y hy => hy.2)
    · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := n) (x := x)).comp
        ((contMDiffOn_iff_contDiffOn.mpr hΘs).mono (by
          simp only [φ, OpenPartialHomeomorph.trans_target]; exact inter_subset_left)) (by
        simp only [φ, OpenPartialHomeomorph.trans_target]; exact fun y hy => hy.2)
  have key : Manifold.IsSubmersionAtOfComplement (fderiv ℝ g (φ₀ x)).ker 𝓘(ℝ, E) 𝓘(ℝ, E'') n
      f x := by
    refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt L φ ψ₀
      hxφ (mem_chart_source E'' (f x)) hφ (IsManifold.chart_mem_maximalAtlas (f x)) ?_
    intro u hu
    have hu' : u ∈ Θ.target := by
      have : u ∈ φ.target := by simpa using hu
      simp only [φ, OpenPartialHomeomorph.trans_target] at this
      exact this.1
    have h2 := hL (Θ.symm u) (Θ.map_target hu')
    rw [Θ.right_inv hu'] at h2
    simpa [φ, g] using h2.symm
  have hdim : Module.finrank ℝ (fderiv ℝ g (φ₀ x)).ker = Module.finrank ℝ F := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ g (φ₀ x) : E →ₗ[ℝ] E'')
    have h2 : Module.finrank ℝ (LinearMap.range (fderiv ℝ g (φ₀ x) : E →ₗ[ℝ] E'')) =
        Module.finrank ℝ E'' := by
      rw [LinearMap.range_eq_top.2 hgs, finrank_top]
    have h3 : Module.finrank ℝ (fderiv ℝ g (φ₀ x)).ker =
      Module.finrank ℝ (LinearMap.ker (fderiv ℝ g (φ₀ x) : E →ₗ[ℝ] E'')) := rfl
    omega
  exact key.trans_F (ContinuousLinearEquiv.ofFinrankEq hdim)

/-- **Submersion criterion.**  Between finite-dimensional real manifolds without boundary the
submersions are the smooth maps with surjective differentials. -/
theorem isSubmersion_iff_surjective_mfderiv {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [IsManifold 𝓘(ℝ, E'') n N] (hn : n ≠ 0) {f : M → N} :
    Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, E'') n f ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E'') n f ∧ ∀ x, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x) := by
  refine ⟨fun h => ⟨h.contMDiff, fun x =>
    surjective_mfderiv hn (h.isSubmersionOfComplement_complement x)⟩, fun ⟨hf, hs⟩ => ?_⟩
  suffices h : Manifold.IsSubmersionOfComplement
      (Fin (Module.finrank ℝ E - Module.finrank ℝ E'') → ℝ) 𝓘(ℝ, E) 𝓘(ℝ, E'') n f from
    h.isSubmersion
  intro x
  have hle : Module.finrank ℝ E'' ≤ Module.finrank ℝ E := by
    let A : E →L[ℝ] E'' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') f x
    exact LinearMap.finrank_le_finrank_of_surjective (f := (A : E →ₗ[ℝ] E'')) (hs x)
  exact isSubmersionAtOfComplement_of_surjective_mfderiv hn _ (by simp; omega) hf (hs x)

/-- Between finite-dimensional manifolds without boundary the quotient manifolds are given by the
surjective submersions. -/
theorem isQuotientManifold_iff [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E'') ∞ N] {p : M → N} :
    Manifold.IsQuotientManifold 𝓘(ℝ, E) 𝓘(ℝ, E'') p ↔
      Surjective p ∧ Manifold.IsSubmersion 𝓘(ℝ, E) 𝓘(ℝ, E'') ∞ p :=
  and_congr_right fun _ => (isSubmersion_iff_surjective_mfderiv (by simp)).symm

/-- Between finite-dimensional manifolds without boundary the embedded submanifolds are given by
the smooth embeddings. -/
theorem isEmbeddedSubmanifold_iff [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E'') ∞ N]
    {i : M → N} :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) 𝓘(ℝ, E'') i ↔
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E'') ∞ i := by
  have h := Manifold.isImmersion_iff_injective_mfderiv (E := E) (E'' := E'') (M := M) (N := N)
    (n := ∞) (by simp) (f := i)
  exact ⟨fun hi => ⟨h.2 ⟨hi.contMDiff, hi.injective_mfderiv⟩, hi.isEmbedding⟩,
    fun hi => ⟨hi.isEmbedding, (h.1 hi.isImmersion).1, (h.1 hi.isImmersion).2⟩⟩

end FurtherNotions.MathlibLinks
