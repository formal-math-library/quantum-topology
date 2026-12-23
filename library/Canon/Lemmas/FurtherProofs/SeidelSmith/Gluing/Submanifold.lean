/-
Submanifolds of a vector space inside an embedded manifold are parametrised subsets of it.
-/
import Canon.Bordism.Higher.Submanifold
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Parametrised
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Submanifolds inside an embedded manifold

A `d`-dimensional submanifold of a vector space is locally the image of `ℝ^d`, by the implicit
function theorem.  When it lies in the image of a manifold modelled on `ℂ^d`, its preimage there is
a parametrised subset.

## Main results

* `SeidelSmith.exists_parametrisation_of_isLocalEquation`: in the vector space.
* `SeidelSmith.exists_isParametrised_preimage`: in the manifold.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a point with a local equation a subset of a vector space is the image of `ℝ^d` under a
smooth map with a linear left inverse. -/
theorem exists_parametrisation_of_isLocalEquation {L : Set E} {y : E} (hy : y ∈ L) {c d : ℕ}
    {F : E → Fin c → ℝ} (hd : c + d = Module.finrank ℝ E) (hF : HigherBord.IsLocalEquation L y F) :
    ∃ (γ : (Fin d → ℝ) → E) (π : E →L[ℝ] (Fin d → ℝ)) (N : Set (Fin d → ℝ)), IsOpen N ∧ 0 ∈ N ∧
      γ 0 = y ∧ ContDiffOn ℝ ∞ γ N ∧ (∀ v ∈ N, γ v ∈ L ∧ π (γ v - y) = v) ∧
      ∀ᶠ z in 𝓝[L] y, π (z - y) ∈ N ∧ γ (π (z - y)) = z := by
  obtain ⟨hFs, hsurj, U, hU, hyU, hLU⟩ := hF
  set D : E →L[ℝ] (Fin c → ℝ) := fderiv ℝ F y
  have hker : Module.finrank ℝ (LinearMap.ker (D : E →ₗ[ℝ] (Fin c → ℝ))) =
      Module.finrank ℝ (Fin d → ℝ) := by
    have h := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] (Fin c → ℝ))
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
    simp only [Module.finrank_fin_fun] at h ⊢
    omega
  obtain ⟨r, hr⟩ := (LinearMap.ker (D : E →ₗ[ℝ] (Fin c → ℝ))).subtype
    |>.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Submodule.injective_subtype _))
  set e := LinearEquiv.ofFinrankEq _ _ hker
  set π : E →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ r) with hπ
  have hFy : F y = 0 := ((hLU ▸ (⟨hy, hyU⟩ : y ∈ L ∩ U)) : y ∈ F ⁻¹' {0} ∩ U).1
  set G : E → (Fin c → ℝ) × (Fin d → ℝ) := fun z => (F z, π (z - y)) with hG
  have hGs : ContDiff ℝ ∞ G := hFs.prodMk (π.contDiff.comp (contDiff_id.sub contDiff_const))
  have hinj : Injective (D.prod π) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    have h3 : r v = 0 := e.injective (h2.trans (map_zero e).symm)
    have h4 : r v = ⟨v, h1⟩ := LinearMap.congr_fun hr ⟨v, h1⟩
    exact congrArg Subtype.val (h4.symm.trans h3)
  set A : E ≃L[ℝ] (Fin c → ℝ) × (Fin d → ℝ) := (LinearMap.linearEquivOfInjective
    (D.prod π : E →ₗ[ℝ] (Fin c → ℝ) × (Fin d → ℝ)) hinj (by
      simp [Module.finrank_prod, hd])).toContinuousLinearEquiv
  have hA : HasFDerivAt G (A : E →L[ℝ] (Fin c → ℝ) × (Fin d → ℝ)) y :=
    ((hFs.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMk
      (π.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y))
  obtain ⟨Γ, hyΓ, hΓU, hΓG, -, hΓs⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hU hyU hGs.contDiffOn hA
  have hGy : Γ y = (0, 0) := by simp [hΓG, hG, hFy]
  set N : Set (Fin d → ℝ) := (fun v => ((0 : Fin c → ℝ), v)) ⁻¹' Γ.target with hN
  have h0N : (0 : Fin d → ℝ) ∈ N := by
    show ((0 : Fin c → ℝ), (0 : Fin d → ℝ)) ∈ Γ.target
    rw [← hGy]
    exact Γ.map_source hyΓ
  refine ⟨fun v => Γ.symm (0, v), π, N, Γ.open_target.preimage (by fun_prop), h0N, ?_,
    hΓs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun v hv => hv, fun v hv => ?_, ?_⟩
  · show Γ.symm (0, 0) = y
    rw [← hGy, Γ.left_inv hyΓ]
  · have h1 : G (Γ.symm (0, v)) = (0, v) := (hΓG _).symm.trans (Γ.right_inv hv)
    have h2 : Γ.symm (0, v) ∈ F ⁻¹' {0} ∩ U := ⟨congrArg Prod.fst h1, hΓU (Γ.map_target hv)⟩
    exact ⟨(hLU.symm ▸ h2 : Γ.symm (0, v) ∈ L ∩ U).1, congrArg Prod.snd h1⟩
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Γ.open_source.mem_nhds hyΓ] with z hz hzL
    have h1 : F z = 0 := (hLU ▸ (⟨hzL, hΓU hz⟩ : z ∈ L ∩ U) : z ∈ F ⁻¹' {0} ∩ U).1
    have h2 : Γ z = (0, π (z - y)) := by rw [hΓG, hG, ← h1]
    refine ⟨?_, ?_⟩
    · show ((0 : Fin c → ℝ), π (z - y)) ∈ Γ.target
      rw [← h2]
      exact Γ.map_source hz
    · show Γ.symm (0, π (z - y)) = z
      rw [← h2, Γ.left_inv hz]

omit [FiniteDimensional ℝ E] in
/-- The velocity of a curve in a subset lies in its tangent cone. -/
theorem mem_tangentConeAt_of_hasDerivAt {L : Set E} {γ : ℝ → E} {v : E} (h : HasDerivAt γ v 0)
    (hL : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ L) : v ∈ tangentConeAt ℝ L (γ 0) := by
  have h0 : (1 : ℝ) ∈ tangentConeAt ℝ {t | γ t ∈ L} 0 := by
    rw [tangentConeAt_of_mem_nhds hL]
    exact mem_univ _
  have h1 := h.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h0
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  exact tangentConeAt_mono (image_subset_iff.2 fun t ht => ht) h1

end VectorSpace

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}

/-- An embedding with injective derivatives has near each point a smooth left inverse in the
chart there. -/
theorem exists_chart_leftInverse (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x)) (x : M) :
    ∃ (ρ : E → Fin d → ℂ) (W : Set E), IsOpen W ∧ ι x ∈ W ∧ ContDiffOn ℝ ∞ ρ W ∧
      ∀ᶠ z in 𝓝 x, ι z ∈ W ∧ ρ (ι z) = chartAt (Fin d → ℂ) x z := by
  set c := chartAt (Fin d → ℂ) x
  have hx : x ∈ c.source := mem_chart_source _ x
  have hca : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hcm : c.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hca).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hca).mdifferentiableOn (by simp)⟩
  have hf : ContDiffOn ℝ ∞ (ι ∘ c.symm) c.target := contMDiffOn_iff_contDiffOn.1
    (hι.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hca))
  have hD : Injective (fderiv ℝ (ι ∘ c.symm) (c x)) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp (c x) ((hι _).mdifferentiableAt (by simp))
      (hcm.mdifferentiableAt_symm (c.map_source hx))]
    exact (hinj _).comp (hcm.symm.mfderiv_injective (c.map_source hx))
  set D : (Fin d → ℂ) →L[ℝ] E := fderiv ℝ (ι ∘ c.symm) (c x)
  obtain ⟨r, hr⟩ := (D : (Fin d → ℂ) →ₗ[ℝ] E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hD)
  set R : E →L[ℝ] (Fin d → ℂ) := LinearMap.toContinuousLinearMap r
  have hg : ContDiffOn ℝ ∞ (R ∘ ι ∘ c.symm) c.target := R.contDiff.comp_contDiffOn hf
  have hgd : Injective (fderiv ℝ (R ∘ ι ∘ c.symm) (c x)) := by
    have h := (R.hasFDerivAt.comp (c x) ((hf.contDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h]
    exact fun v w hvw => by
      have h1 : ∀ v, R (D v) = v := LinearMap.congr_fun hr
      exact (h1 v).symm.trans (hvw.trans (h1 w))
  obtain ⟨H, hH, hHc, hHg, -, hHs⟩ :=
    FloerAnalysis.TorusChart.exists_localDiffeo c.open_target (c.map_source hx) hg hgd
  have hval : ∀ z ∈ c.source, H (c z) = R (ι z) := fun z hz => by
    rw [hHg]
    simp [c.left_inv hz]
  refine ⟨H.symm ∘ R, R ⁻¹' H.target, H.open_target.preimage R.continuous, ?_,
    hHs.comp R.contDiff.contDiffOn fun z hz => hz, ?_⟩
  · show R (ι x) ∈ H.target
    rw [← hval x hx]
    exact H.map_source hH
  · filter_upwards [c.open_source.mem_nhds hx,
      (c.continuousAt hx).preimage_mem_nhds (H.open_source.mem_nhds hH)] with z hz hz'
    refine ⟨?_, ?_⟩
    · show R (ι z) ∈ H.target
      rw [← hval z hz]
      exact H.map_source hz'
    · show H.symm (R (ι z)) = c z
      rw [← hval z hz, H.left_inv hz']

/-- **A submanifold in the image of an embedded manifold is a parametrised subset of it.**  The
derivative of the parametrisation has its values in the tangent cones. -/
theorem exists_isParametrised_preimage (hemb : Topology.IsEmbedding ι)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x)) {L : Set E}
    (hL : HigherBord.IsSubmanifold d L) (hLι : L ⊆ range ι) {x : M} (hx : ι x ∈ L) :
    ∃ P A, IsParametrised (ι ⁻¹' L) x P A ∧
      ∀ v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x (A v) ∈ tangentConeAt ℝ L (ι x) := by
  obtain ⟨m, F, hd, hF⟩ := hL _ hx
  obtain ⟨γ, π, N, hN, h0N, hγ0, hγ, hγL, hnear⟩ :=
    exists_parametrisation_of_isLocalEquation hx hd hF
  obtain ⟨ρ, W, hW, hxW, hρ, hρι⟩ := exists_chart_leftInverse hι hinj x
  set c := chartAt (Fin d → ℂ) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  -- points of the image near `ι x` come from the chart
  have hgood := hρι.and (c.open_source.mem_nhds hxc)
  rw [hemb.isInducing.nhds_eq_comap, eventually_comap] at hgood
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 hgood
  have hγN : ContinuousOn γ N := hγ.continuousOn
  set N' : Set (Fin d → ℝ) := N ∩ γ ⁻¹' (V ∩ W) with hN'
  have hN'o : IsOpen N' := hγN.isOpen_inter_preimage hN (hVo.inter hW)
  have h0N' : (0 : Fin d → ℝ) ∈ N' := ⟨h0N, by
    rw [mem_preimage, hγ0]
    exact ⟨hxV, hxW⟩⟩
  have hpt : ∀ v ∈ N', ι (c.symm (ρ (γ v))) = γ v ∧ c.symm (ρ (γ v)) ∈ c.source ∧
      c (c.symm (ρ (γ v))) = ρ (γ v) := fun v hv => by
    obtain ⟨z, hz⟩ := hLι (hγL v hv.1).1
    obtain ⟨⟨-, h1⟩, h2⟩ := hV _ hv.2.1 z hz
    rw [hz] at h1
    rw [h1, c.left_inv h2]
    exact ⟨hz, h2, rfl⟩
  classical
  set P : (Fin d → ℝ) → M := fun v => if v ∈ N' then c.symm (ρ (γ v)) else x with hP
  have hPv : ∀ v ∈ N', P v = c.symm (ρ (γ v)) := fun v hv => if_pos hv
  have hcP : ∀ v ∈ N', c (P v) = ρ (γ v) := fun v hv => by rw [hPv v hv, (hpt v hv).2.2]
  have hιP : ∀ v ∈ N', ι (P v) = γ v := fun v hv => by rw [hPv v hv, (hpt v hv).1]
  have hs : ContDiffOn ℝ ∞ (fun v => c (P v)) N' :=
    (hρ.comp (hγ.mono inter_subset_left) fun v hv => hv.2.2).congr hcP
  have hP0 : P 0 = x := hemb.injective ((hιP 0 h0N').trans hγ0)
  set A : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ (fun v => c (P v)) 0
  have hA : HasFDerivAt (fun v => c (P v)) A 0 :=
    ((hs.contDiffAt (hN'o.mem_nhds h0N')).differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the embedding at the velocities
  set D : (Fin d → ℂ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x
  have hD : HasFDerivAt (ι ∘ c.symm) D (c x) := by
    have h := ((hι x).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, chartAt_self_eq, mfld_simps] at h
    exact hasFDerivWithinAt_univ.1 h
  have hDA : HasFDerivAt γ (D.comp A) 0 := by
    have h : HasFDerivAt ((ι ∘ c.symm) ∘ fun v => c (P v)) (D.comp A) 0 :=
      HasFDerivAt.comp (0 : Fin d → ℝ) (by rw [hP0]; exact hD) hA
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hN'o.mem_nhds h0N'] with v hv
    show γ v = ι (c.symm (c (P v)))
    rw [hcP v hv, (hpt v hv).1]
  refine ⟨P, A, ⟨hP0, fun v => ?_, ⟨N', hN'o, h0N', hs, fun v hv => ?_⟩, hA, ?_, fun N₁ hN₁ => ?_⟩,
    fun v => ?_⟩
  · by_cases hv : v ∈ N'
    · rw [mem_preimage, hιP v hv]
      exact (hγL v hv.1).1
    · rw [hP]
      simpa [hv] using hx
  · rw [hPv v hv]
    exact (hpt v hv).2.1
  · have h1 : HasFDerivAt (fun v => π (γ v - ι x)) (π.comp (D.comp A)) 0 :=
      π.hasFDerivAt.comp (0 : Fin d → ℝ) (hDA.sub_const _)
    have h2 : HasFDerivAt (fun v => π (γ v - ι x)) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) 0 :=
      (hasFDerivAt_id _).congr_of_eventuallyEq
        (mem_of_superset (hN.mem_nhds h0N) fun v hv => (hγL v hv).2)
    have h3 := h1.unique h2
    exact fun v w hvw => by
      have h4 : ∀ v, π (D (A v)) = v := fun v => ContinuousLinearMap.ext_iff.1 h3 v
      exact (h4 v).symm.trans ((congrArg (fun u => π (D u)) hvw).trans (h4 w))
  · have hι' : Tendsto ι (𝓝[ι ⁻¹' L] x) (𝓝[L] (ι x)) :=
      tendsto_nhdsWithin_iff.2 ⟨hemb.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin⟩
    have hπ : Tendsto (fun z => π (ι z - ι x)) (𝓝[ι ⁻¹' L] x) (𝓝 0) := by
      have h := (π.continuous.comp (hemb.continuous.sub continuous_const)).tendsto
        (f := fun z => π (ι z - ι x)) x
      rw [sub_self, map_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [hι'.eventually hnear, hπ (inter_mem hN₁ (hN'o.mem_nhds h0N')),
      nhdsWithin_le_nhds hρι, nhdsWithin_le_nhds (c.open_source.mem_nhds hxc)] with z hz hz1 hz2 hz3
    refine ⟨_, hz1.1, ?_⟩
    rw [hPv _ hz1.2, hz.2, hz2.2, c.left_inv hz3]
  · have h1 : HasDerivAt (fun t : ℝ => γ (t • v)) (D (A v)) 0 := by
      have h2 : HasFDerivAt γ (D.comp A) ((0 : ℝ) • v) := by rwa [zero_smul]
      simpa [comp_def] using h2.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have h2 := mem_tangentConeAt_of_hasDerivAt h1 (L := L) (by
      have h3 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.smul continuous_const).tendsto (f := fun t : ℝ => t • v) 0
      filter_upwards [h3 (hN.mem_nhds h0N)] with t ht
      exact (hγL _ ht).1)
    rwa [zero_smul, hγ0] at h2

end Manifold

end SeidelSmith
