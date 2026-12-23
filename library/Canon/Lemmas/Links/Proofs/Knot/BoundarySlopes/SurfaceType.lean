import Canon.Bridge.Proofs.Manifold3.HakenSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDomain
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes

/-!
# Compact orientable topological surfaces have a type

A compact connected orientable surface with boundary lies in the closed surface that arises by
capping its boundary circles, and is there a domain bounded by circles.

## Main results

* `exists_isOfType`
-/

open Set Function Topology

noncomputable section

namespace Published.Links.BoundarySlope

/-- **Every compact connected orientable surface has a type.** -/
theorem exists_isOfType {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (h : Canon.IsOrientableManifold 2 X) : ∃ g n, Surface.IsOfType X g n 0 := by
  have := h.1.t2Space
  obtain ⟨κ, _, ⟨B⟩⟩ := h.1.nonempty_circleBoundary
  have := B.connectedSpace_cappedSet
  have : CompactSpace B.cappedSet := isCompact_iff_compactSpace.1 B.isCompact_cappedSet
  have hC := B.isOrientableManifold_cappedSet h
  have := hC.1.t2Space
  have := hC.1.secondCountable
  have huniv := B.manifoldInterior_cappedSet h.1
  obtain ⟨cs, -⟩ := Canon.exists_chartedSpace_isManifold_of_surface huniv
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_closed hC
  have hpl : ∀ y ∈ range B.inclusion, Surface.IsPlanarAt y := fun y _ => huniv.superset (mem_univ y)
  have hcl : IsClosed (range B.inclusion) := (isCompact_range B.inclusion.continuous).isClosed
  let e := B.isEmbedding_inclusion.toHomeomorph
  have hp : ∀ x, Surface.IsPlanarAt (e x) ↔ x ∈ Canon.manifoldInterior 2 X := fun x =>
    Surface.isPlanarAt_homeomorph_iff e
  have hint : interior (range B.inclusion) = B.inclusion '' Canon.manifoldInterior 2 X := by
    rw [← Surface.image_isPlanarAt_eq_interior hpl]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective z
      exact ⟨x, (hp x).1 hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, (hp x).2 hx, rfl⟩
  let σ := Fintype.equivFin κ
  obtain ⟨k, hk, -⟩ := FurtherProofs.InstantonKnot.exists_isOfType_of_frontier hg hcl
    (isConnected_range B.inclusion.continuous) (by
      refine (closure_minimal interior_subset hcl).antisymm ?_
      rintro _ ⟨x, rfl⟩
      rw [hint]
      exact B.inclusion_mem_closure_image_interior h.1 x)
    (γ := fun i => B.inclusion ∘ B.circle (σ.symm i))
    (fun i => B.isEmbedding_inclusion.comp
      ((B.circle _).continuous.isClosedEmbedding (B.circle_injective _)).isEmbedding)
    (fun i j hij => by
      simp only [range_comp]
      exact (disjoint_image_iff B.isEmbedding_inclusion.injective).2
        (B.disjoint_circle fun h => hij (σ.symm.injective h)))
    (by
      rw [hcl.frontier_eq, hint, ← image_univ, ← image_sdiff B.isEmbedding_inclusion.injective,
        ← compl_eq_univ_sdiff]
      simp only [range_comp, ← image_iUnion]
      exact congrArg _ (B.iUnion_circle.symm.trans (σ.symm.surjective.iUnion_comp _).symm))
  exact ⟨k, _, hk.of_homeomorph e.symm⟩

end Published.Links.BoundarySlope
