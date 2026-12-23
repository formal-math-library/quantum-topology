/-
The fundamental class of a compact Riemann surface with boundary.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Lasagna.Decomposition.SurfaceCycle
import Canon.Lemmas.FurtherProofs.SkeinCount.Zeros
import Canon.Lemmas.SkeinCount.BoundaryTurn
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.TopManifold.CollarRestriction

/-!
# The fundamental class by cycles and by discs

The fundamental class of a compact Riemann surface with boundary is given by the fundamental cycles
of its complex orientation, or as the class which restricts to those of the small holomorphic discs.
The two are the same.

## Main results

* `FurtherNotions.SkeinCountTests.eq_zero_of_forall_pairRestriction`: a relative top class is determined
  by its restrictions to the interior points.
* `FurtherNotions.SkeinCountTests.exists_holomorphicDisc`: discs about interior points.
* `FurtherNotions.SkeinCountTests.relChainClass_eq_discClass`: fundamental cycles at interior points.
* `FurtherNotions.SkeinCountTests.existsUnique_isLocallyDisc`: the fundamental class exists and is
  unique.
-/

noncomputable section

open Set Metric Topology Module AlgebraicTopology CategoryTheory SkeinsOnBranes JHolomorphic
  EuclideanHalfSpace SkeinCount
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

open scoped unitInterval in
/-- A relative top class of a compact manifold whose restrictions to all interior points vanish is
zero. -/
theorem eq_zero_of_forall_pairRestriction {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [CompactSpace M] (hM : TopManifold.IsTopologicalManifold n M)
    (δ : relativeHomology ℤ (univ : Set M) (TopManifold.boundary n M) (subset_univ _) n)
    (hδ : ∀ x (hx : x ∉ TopManifold.boundary n M),
      (TopManifold.pairRestriction ℤ (TopManifold.boundary n M) x hx).hom δ = 0) : δ = 0 := by
  have := hM.t2Space
  obtain ⟨k, hk, hk0, -, hop⟩ := TopManifold.exists_boundaryCollar hM
  let φ : C(I × I, I) := ⟨fun p => ⟨max 0 ((1 + p.2) * p.1 - p.2), le_max_left _ _,
    max_le zero_le_one (by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2])⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  have hφ1 : ∀ s, φ (1, s) = 1 := fun s => Subtype.ext (by simp [φ])
  obtain ⟨G, hG, hG'⟩ := TopManifold.exists_collarPush_map hk hop φ hφ1
  have hG0 : ∀ x, G (x, 0) = x := fun x => by
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      rw [hG, show φ (τ, 0) = τ from Subtype.ext (by simpa [φ] using τ.2.1)]
    · exact hG' x hx 0
  have hGb : ∀ x ∈ TopManifold.boundary n M, ∀ s, G (x, s) ∈ TopManifold.boundary n M :=
    fun x hx s => by
      have h := hG ⟨x, hx⟩ 0 s
      rw [hk0, show φ (0, s) = 0 from Subtype.ext (by simpa [φ] using s.2.1), hk0] at h
      exact h ▸ hx
  set K : Set M := (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ with hKdef
  have hK : IsCompact K :=
    (TopManifold.isOpen_image_collar_lt hk hop (by norm_num)).isClosed_compl.isCompact
  have hBK : MapsTo (ContinuousMap.id M) (TopManifold.boundary n M) Kᶜ := fun x hx =>
    notMem_compl_iff.2 ⟨(⟨x, hx⟩, 0), by simp, hk0 ⟨x, hx⟩⟩
  let ρ : C(M, M) := G.comp ⟨fun x => (x, 1), by fun_prop⟩
  have hρ : MapsTo ρ Kᶜ (TopManifold.boundary n M) := fun x hx => by
    obtain ⟨⟨q, τ⟩, hτ, rfl⟩ := notMem_compl_iff.1 hx
    have h := hG q τ 1
    rw [show φ (τ, 1) = 0 from Subtype.ext (by
      have : (τ : ℝ) < 1 / 2 := hτ
      simp [φ]
      linarith), hk0] at h
    exact (show ρ (k (q, τ)) = q from h) ▸ q.2
  have himage : (relativeHomology.map ℤ (ContinuousMap.id M)
      (subset_univ (TopManifold.boundary n M)) (subset_univ Kᶜ) (mapsTo_univ _ _) hBK n).hom δ =
        0 := by
    refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ (fun y => ?_) hK).2 _
      fun y hy => ?_
    · obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
      exact ⟨Φ.source, Φ.source.domRestrict Φ, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
    · have hyB : y ∉ TopManifold.boundary n M := fun h => hBK h hy
      exact (congrArg (fun φ => φ.hom δ) (relativeHomology.map_id_comp_map_id ℤ
        (subset_univ _) (subset_univ Kᶜ) (subset_univ ({y}ᶜ : Set M)) (mapsTo_univ _ _) hBK
        (mapsTo_univ _ _) (fun _ hw => compl_subset_compl.2 (singleton_subset_iff.2 hy) hw)
        (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val ⟨y, hyB⟩) n)).trans (hδ y hyB)
  have hhom := relativeHomology.map_eq_of_homotopy ℤ (f := ContinuousMap.id M)
    (g := ρ.comp (ContinuousMap.id M)) (mapsTo_id _) (hρ.comp hBK) G hG0 (fun _ => rfl) hGb n
  rw [relativeHomology.map_id ℤ _ (mapsTo_univ _ _) (mapsTo_id _) n,
    relativeHomology.map_comp ℤ (ContinuousMap.id M) ρ _ (subset_univ Kᶜ) _
      (mapsTo_univ _ _) hBK (mapsTo_univ _ _) hρ n] at hhom
  have e := congrArg (fun φ => φ.hom δ) hhom
  simp only [ModuleCat.id_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [e, himage, map_zero]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- About every interior point of a Riemann surface there is a small holomorphic disc. -/
theorem exists_holomorphicDisc {p : S} (hp : p ∈ (𝓡∂ 2).interior S) : ∃ φ : ℂ → S, φ 0 = p ∧
    ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
    MapsTo φ (closedBall 0 1) ((𝓡∂ 2).interior S) ∧
    ∃ r > 0, DifferentiableOn ℂ
      (toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 r) := by
  set e := chartAt (EuclideanHalfSpace 2) p
  have hps : p ∈ e.source := mem_chart_source _ p
  set a : ℂ := toComplex (e p)
  have ha0 : 0 < a.im := (mem_interior_iff_chart (chart_mem_atlas _ p) hps).1 hp
  have hae : ofComplex a = e p := ofComplex_toComplex _
  have hnhds : ∀ᶠ w in 𝓝 a, 0 < w.im ∧ ofComplex w ∈ e.target :=
    (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds ha0)).and
      (continuous_ofComplex.continuousAt.eventually
        (e.open_target.mem_nhds (hae ▸ e.map_source hps)))
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnhds
  let ψ : ℂ → ℂ := fun z => a + r * z
  have hψ : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (ψ z).im ∧ ofComplex (ψ z) ∈ e.target := fun z hz =>
    hr' (mem_closedBall_iff_norm.2 (by
      simpa [ψ, abs_of_pos hr] using
        mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)))
  have h0 : e.symm (ofComplex (ψ 0)) = p := by simp [ψ, hae, e.left_inv hps]
  have hsrc : ∀ z ∈ closedBall (0 : ℂ) 1, toComplex (e (e.symm (ofComplex (ψ z)))) = ψ z :=
    fun z hz => by rw [e.right_inv (hψ z hz).2, toComplex_ofComplex (hψ z hz).1.le]
  refine ⟨fun z => e.symm (ofComplex (ψ z)), h0, ?_, fun z hz w hw h => ?_, fun z hz => ?_,
    1, one_pos, ?_⟩
  · exact e.continuousOn_symm.comp (continuous_ofComplex.comp (by fun_prop)).continuousOn
      fun z hz => (hψ z hz).2
  · have := (hsrc z hz).symm.trans ((congrArg (toComplex ∘ e) h).trans (hsrc w hw))
    exact mul_left_cancel₀ (by exact_mod_cast hr.ne') (add_left_cancel this)
  · rw [mem_interior_iff_chart (chart_mem_atlas _ p) (e.map_target (hψ z hz).2), hsrc z hz]
    exact (hψ z hz).1
  · beta_reduce
    rw [h0]
    exact (by fun_prop : Differentiable ℂ ψ).differentiableOn.congr fun z hz =>
      hsrc z (ball_subset_closedBall hz)

/-- **The fundamental class is unique.** -/
theorem eq_of_isLocallyDisc [CompactSpace S]
    {z z' : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2}
    (hz : IsLocallyDisc z) (hz' : IsLocallyDisc z') : z = z' := by
  have hM : TopManifold.IsTopologicalManifold 2 S :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  have key := eq_zero_of_forall_pairRestriction hM
  rw [TopManifold.boundary_eq_modelBoundary] at key
  refine sub_eq_zero.1 (key (z - z') fun x hx => ?_)
  obtain ⟨φ, rfl, hc, hi, hm, hr⟩ := exists_holomorphicDisc (p := x)
    (by rwa [← (𝓡∂ 2).compl_boundary])
  rw [map_sub, sub_eq_zero]
  exact (hz φ _ hc hi hm hr).trans (hz' φ _ hc hi hm hr).symm

omit [BorderedRiemannSurface S] in
/-- The differential of a map of the plane to a surface with a complex derivative. -/
theorem hasMFDerivAt_of_hasDerivAt {f : ℂ → S} {a c : ℂ} (hf : ContinuousAt f a)
    (hc : HasDerivAt (toComplex ∘ chartAt (EuclideanHalfSpace 2) (f a) ∘ f) c a) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) f a ((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (ContinuousLinearMap.mul ℝ ℂ c)) := by
  refine ⟨hf, ?_⟩
  rw [show writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡∂ 2) a f =
      planeEquiv.symm ∘ (toComplex ∘ chartAt (EuclideanHalfSpace 2) (f a) ∘ f) from
    funext fun v => planeEquiv.eq_symm_apply.2 rfl]
  exact ((planeEquiv.symm.hasFDerivAt.comp a (hc.hasFDerivAt.restrictScalars ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v =>
      congrArg planeEquiv.symm (mul_comm _ _))).hasFDerivWithinAt

/-- Such a map preserves the orientation where the derivative is not zero. -/
theorem preservesAt_of_hasDerivAt {f : ℂ → S} {a c : ℂ} (hf : ContinuousAt f a) (h0 : c ≠ 0)
    (hc : HasDerivAt (toComplex ∘ chartAt (EuclideanHalfSpace 2) (f a) ∘ f) c a) :
    planeOrientation.PreservesAt (BorderedRiemannSurface.orientation S) f a := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex
    finrank_euclideanSpace_fin Complex.basisOneI
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)) rfl rfl ?_
  rw [(hasMFDerivAt_of_hasDerivAt hf hc).mfderiv]
  have hn := Complex.normSq_pos.2 h0
  rw [Complex.normSq_apply] at hn
  have e : ∀ z : ℂ, planeEquiv.symm z = WithLp.toLp 2 ![z.im, z.re] := fun z =>
    planeEquiv.symm_apply_eq.2 (by rw [planeEquiv_apply]; simp)
  have key : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)).det
      (fun i => planeEquiv.symm (c * Complex.basisOneI i)) = c.re * c.re + c.im * c.im := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, e]
  exact hn.trans_eq key.symm

omit [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] in
/-- The class of a disc is that of its simplex. -/
theorem discClass_eq_relChainClass {φ : ℂ → S} (hc : ContinuousOn φ (closedBall 0 1)) {L : Set S}
    (hL : MapsTo φ (sphere 0 1) L) : discClass L φ = relChainClass L 2 (Finsupp.single
      (SingularSimplex.ofMap ⟨fun t => φ (discSimplex t),
        hc.comp_continuous continuous_discSimplex discSimplex_mem_closedBall⟩) 1) := by
  rw [discClass, dif_pos ⟨hc.comp_continuous continuous_discSimplex discSimplex_mem_closedBall, hL⟩,
    SpineCalculus.ofSimplex_univ_eq_relChainClass]

/-- **At an interior point the fundamental cycles are the small holomorphic discs.** -/
theorem relChainClass_eq_discClass {z : singularChain S 2}
    (hz : Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z) {φ : ℂ → S}
    (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (closedBall 0 1))
    (hx : (𝓡∂ 2).IsInteriorPoint (φ 0)) {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ
      (toComplex ∘ chartAt (EuclideanHalfSpace 2) (φ 0) ∘ φ) (ball 0 r)) :
    relChainClass {φ 0}ᶜ 2 z = discClass ({φ 0}ᶜ : Set S) φ := by
  set e := chartAt (EuclideanHalfSpace 2) (φ 0)
  -- the disc as a map of the plane
  have hmem : ∀ w : ℂ, (max 1 ‖w‖)⁻¹ • w ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _
  have hball : ∀ w ∈ closedBall (0 : ℂ) 1, (max 1 ‖w‖)⁻¹ • w = w := fun w hw => by
    rw [max_eq_left (mem_closedBall_zero_iff.1 hw), inv_one, one_smul]
  let f : C(ℂ, S) := ⟨fun w => φ ((max 1 ‖w‖)⁻¹ • w), hc.comp_continuous
    (((continuous_const.max continuous_norm).inv₀ fun w => by positivity).smul continuous_id) hmem⟩
  have hf0 : f 0 = φ 0 := congrArg φ (smul_zero _)
  have hfφ : f =ᶠ[𝓝 0] φ := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw using congrArg φ (hball w hw)
  have hinj : ∀ w, f w = f 0 → w = 0 := fun w h => by
    have h1 := hi (hmem w) (mem_closedBall_self zero_le_one) (h.trans hf0)
    exact (smul_eq_zero.1 h1).resolve_left (by positivity)
  -- it preserves the orientation at the centre
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ w ∈ ball (0 : ℂ) δ, w ∈ ball (0 : ℂ) r ∧
      w ∈ closedBall (0 : ℂ) 1 ∧ φ w ∈ e.source :=
    Metric.eventually_nhds_iff_ball.1 (Filter.inter_mem (ball_mem_nhds (0 : ℂ) hr)
      (Filter.inter_mem (closedBall_mem_nhds (0 : ℂ) one_pos)
        ((hc.continuousAt (closedBall_mem_nhds (0 : ℂ) one_pos)).eventually
          (e.open_source.mem_nhds (mem_chart_source _ (φ 0))))))
  have hder : deriv (toComplex ∘ e ∘ φ) 0 ≠ 0 :=
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball
      (hd.mono fun w hw => (hδ' w hw).1) (fun v hv w hw h => hi (hδ' v hv).2.1 (hδ' w hw).2.1
        (e.injOn (hδ' v hv).2.2 (hδ' w hw).2.2 (toComplex_injective h))) (mem_ball_self hδ)
  have hf' : HasDerivAt (toComplex ∘ chartAt (EuclideanHalfSpace 2) (f 0) ∘ f)
      (deriv (toComplex ∘ e ∘ φ) 0) 0 := by
    rw [hf0]
    exact (hd.differentiableAt (ball_mem_nhds (0 : ℂ) hr)).hasDerivAt.congr_of_eventuallyEq
      (hfφ.fun_comp (toComplex ∘ e))
  have hcont := f.continuous.continuousAt (x := 0)
  have key := isLocalCycleAt_discSimplex.push Complex.finrank_real_complex f
    BoundarylessManifold.isInteriorPoint (hf0 ▸ hx)
    (hasMFDerivAt_of_hasDerivAt hcont hf').mdifferentiableAt
    (preservesAt_of_hasDerivAt hcont hder hf') hinj
  rw [hf0, singularChainPush_single] at key
  have hsphere : MapsTo φ (sphere 0 1) {φ 0}ᶜ := fun w hw h => ne_of_mem_sphere hw one_ne_zero
    (hi (sphere_subset_closedBall hw) (mem_closedBall_self zero_le_one) h)
  have hb : singularChainBoundary S 2 z ∈ singularChainsIn S {φ 0}ᶜ 1 :=
    singularChainsIn_mono (fun p hp h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
      ((show p = φ 0 from h) ▸ hp)) 1 hz.2.1
  have hrel := Manifold.IsLocalCycleAt.homologousRel hz.1 hx (hz.2.2 _ hx) key
  rw [relChainClass_eq_of_homologousRel (n := 2) hb hrel, discClass_eq_relChainClass hc hsphere]
  congr 2
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [toMap_singularSimplexMap]
  exact congrArg φ (hball _ (discSimplex_mem_closedBall t))

/-- Fundamental cycles restrict to the classes of the small holomorphic discs. -/
theorem isLocallyDisc_relChainClass {z : singularChain S 2}
    (hz : Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z) :
    IsLocallyDisc (relChainClass ((𝓡∂ 2).boundary S) 2 z) := fun φ h₀ hc hi hm ⟨r, hr, hd⟩ => by
  rw [map_relChainClass (ContinuousMap.id S) h₀ hz.2.1, ← relChainClass_eq_discClass hz hc hi
    (hm (mem_closedBall_self zero_le_one)) hr hd, singularChainPush,
    show singularSimplexMap 2 (ContinuousMap.id S) = id from
      funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.lmapDomain_id,
    LinearMap.id_apply]

/-- **A compact Riemann surface with boundary has exactly one fundamental class.** -/
theorem existsUnique_isLocallyDisc [CompactSpace S] :
    ∃! z : relativeHomology ℤ (univ : Set S) ((𝓡∂ 2).boundary S) (subset_univ _) 2,
      IsLocallyDisc z := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_surface
    (BorderedRiemannSurface.orientation S)
  exact ⟨_, isLocallyDisc_relChainClass hz,
    fun _ h => eq_of_isLocallyDisc h (isLocallyDisc_relChainClass hz)⟩

end FurtherNotions.SkeinCountTests

end
