/-
Existence of gluings of link cobordisms.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Framing
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ProductGluing
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SurfaceGluing

/-!
# Existence of gluings

Two link cobordisms with a common end can be glued.

## Main results

* `FurtherTheorems.LinksInSpheres.Cobordism.exists_isGluing`: the gluing.
* `FurtherTheorems.LinksInSpheres.OrientedCobordism.exists_isGluingBy`: without framings.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric Manifold FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- A surface that is a product near an end is carried to one by an embedding. -/
theorem IsProductNearEnd.map {S W V : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [IsManifold (𝓡 3) ∞ S] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) W] [IsManifold (𝓡∂ (3 + 1)) ∞ W]
    [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (3 + 1)) V]
    [IsManifold (𝓡∂ (3 + 1)) ∞ V] {K : OrientedFramedLink (𝓡 3) S}
    {c : EuclideanHalfSpace 1 × S → W} {s : ℝ} {F : OrientedSurface (𝓡∂ (3 + 1)) W}
    (h : IsProductNearEnd K c s F) {j : W → V} {G : OrientedSurface (𝓡∂ (3 + 1)) V}
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c)
    (hj : MDifferentiable (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j)
    (h1 : ∀ p, j (c p) ∈ G.carrier ↔ c p ∈ F.carrier) (h2 : mapFrames j F ⊆ G.frames) :
    IsProductNearEnd K (fun p => j (c p)) s G := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun t ht => ⟨fun x => (h1 _).trans ((h t ht).1 x),
    fun v hv => h2 ⟨_, (h t ht).2 v hv, ?_⟩⟩⟩
  exact Prod.ext (tangentMap_comp_at _ (hj _) (hc _)).symm (tangentMap_comp_at _ (hj _) (hc _)).symm

/-- A framing that is a product near an end is carried to one by a map. -/
theorem IsFramedNearEnd.map {S W V : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [IsManifold (𝓡 3) ∞ S] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) W] [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) V] {K : OrientedFramedLink (𝓡 3) S}
    {c : EuclideanHalfSpace 1 × S → W} {N : Set (TangentBundle (𝓡∂ (3 + 1)) W)}
    (h : IsFramedNearEnd K c N) {j : W → V} {N' : Set (TangentBundle (𝓡∂ (3 + 1)) V)}
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c)
    (hj : MDifferentiable (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j)
    (h' : tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j '' N ⊆ N') :
    IsFramedNearEnd K (fun p => j (c p)) N' := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun t ht v hv => h' ⟨_, h t ht v hv, (tangentMap_comp_at _ (hj _) (hc _)).symm⟩⟩

/-- A 3-sphere is connected. -/
theorem LinkInSphere.connectedSpace (X : LinkInSphere) : ConnectedSpace X.sphere.carrier := by
  obtain ⟨ν⟩ := X.isSphere'
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) _ zero_le_one)
  exact ν.toHomeomorph.symm.surjective.connectedSpace ν.toHomeomorph.symm.continuous

variable {X Y Z : LinkInSphere}

/-- Two oriented link cobordisms with a common end can be glued, with the collars of the other two
ends. -/
theorem OrientedCobordism.exists_isGluingBy (C₁ : OrientedCobordism X Y)
    (C₂ : OrientedCobordism Y Z) : ∃ (C : OrientedCobordism X Z) (j₁ : _) (j₂ : _),
      C₁.IsGluingBy C₂ C j₁ j₂ ∧ C.space.inCollar = (fun p => j₁ (C₁.space.inCollar p)) ∧
        C.space.outCollar = fun p => j₂ (C₂.space.outCollar p) := by
  have h := isGluing_glue C₁.space C₂.space
  obtain ⟨ν⟩ := Y.isSphere'
  obtain ⟨eW⟩ : Nonempty ((glue C₁.space C₂.space).carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯
      (Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    have := X.connectedSpace
    have := Y.connectedSpace
    have := Z.connectedSpace
    obtain ⟨e₁⟩ := C₁.isProduct'
    obtain ⟨e₂⟩ := C₂.isProduct'
    obtain ⟨f⟩ := X.isSphere'
    exact nonempty_diffeomorph_prod_of_isGluing h e₁ e₂ f
  obtain ⟨F, hc, hb, hf⟩ := exists_gluedSurface h ν eW C₁.boundary_surface' C₂.boundary_surface'
    C₁.outgoing' C₂.incoming'
  refine ⟨⟨glue C₁.space C₂.space, ⟨eW⟩, F, hb, ?_, ?_⟩, _, _, ⟨h, hc, hf⟩, rfl, rfl⟩
  · refine C₁.incoming'.map
      (C₁.space.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
      (h.contMDiff_left.mdifferentiable (by simp)) (fun p => ?_) (hf ▸ subset_union_left)
    rw [hc]
    constructor
    · rintro (hp | ⟨w, -, hw⟩)
      · exact h.injective_left.mem_set_image.1 hp
      · obtain ⟨y, hy, -⟩ := (h.eq_iff _ _).1 hw.symm
        exact (disjoint_left.1 C₁.space.disjoint_range (mem_range_self p)
          (hy ▸ mem_range_self _)).elim
    · exact fun hp => Or.inl (mem_image_of_mem _ hp)
  · refine C₂.outgoing'.map
      (C₂.space.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
      (h.contMDiff_right.mdifferentiable (by simp)) (fun p => ?_) (hf ▸ subset_union_right)
    rw [hc]
    constructor
    · rintro (⟨w, -, hw⟩ | hp)
      · obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hw
        exact (disjoint_left.1 C₂.space.disjoint_range (hy ▸ mem_range_self _)
          (mem_range_self p)).elim
      · exact h.injective_right.mem_set_image.1 hp
    · exact fun hp => Or.inr (mem_image_of_mem _ hp)

/-- Two link cobordisms with a common end can be glued. -/
theorem Cobordism.exists_isGluing (C₁ : Cobordism X Y) (C₂ : Cobordism Y Z) :
    ∃ C : Cobordism X Z, IsGluing C₁ C₂ C := by
  obtain ⟨C, j₁, j₂, h, hin, hout⟩ := C₁.exists_isGluingBy C₂.toOrientedCobordism
  obtain ⟨h₁, f₁, g₁⟩ := C₁.isFraming'
  obtain ⟨h₂, f₂, g₂⟩ := C₂.isFraming'
  refine ⟨⟨C, tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ '' C₁.framing ∪
    tangentMap (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ '' C₂.framing,
    isFraming_glued h.1 C₁.outgoing' C₂.incoming' h.2.1 h.2.2 h₁ h₂ g₁ f₂, ?_, ?_⟩, j₁, j₂, h, rfl⟩
  · rw [hin]
    exact f₁.map (C₁.space.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
      (h.1.contMDiff_left.mdifferentiable (by simp)) subset_union_left
  · rw [hout]
    exact g₂.map
      (C₂.space.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
      (h.1.contMDiff_right.mdifferentiable (by simp)) subset_union_right

end FurtherTheorems.LinksInSpheres

end
