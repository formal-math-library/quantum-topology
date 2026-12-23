import Canon.Manifold3.Hierarchy.Proofs.CutCore
import Canon.Manifold3.Hierarchy.Proofs.CutUnique

/-!
# The core of a cut frame is the manifold cut along the surface

The proofs cut a 3-manifold along a surface with the help of a slab and a collar, `Canon.CutFrame`,
and call what is left off the open unit slab `Canon.CutFrame.cutCore`.  Officially a manifold is cut
along a surface by the relation `Manifold3.IsCutAlong`, as the result depends on the product
neighbourhood that is taken away.  The core is one such result, and the others are its images under
the homeomorphisms of the manifold that fix the surface.
-/

open Set Topology

namespace Published3.Links

/-- Let a compact surface have a slab and a collar as in `Canon.CutFrame`; every smooth two-sided
surface of a compact manifold does.  A set is the manifold cut along the surface exactly when a
homeomorphism of the manifold that fixes the surface carries the core of the slab onto it. -/
theorem isCutAlong_iff_exists_image_cutCore_eq {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M} (hS : IsCompact S) (D : Canon.CutFrame S)
    (X : Set M) :
    Manifold3.IsCutAlong S X ↔ ∃ e : M ≃ₜ M, (∀ x ∈ S, e x = x) ∧ e '' D.cutCore = X := by
  have hD := NormalSurfaces.Haken.Hierarchy.isCutAlong_cutCore hS D
  refine ⟨fun h => NormalSurfaces.Haken.Hierarchy.exists_homeomorph_image_eq_of_isCutAlong hS h hD,
    ?_⟩
  rintro ⟨e, he, rfl⟩
  obtain ⟨c, hc, h0, hcl, hX⟩ := hD
  refine ⟨e ∘ c, e.isOpenEmbedding.comp hc, fun x => by simp [h0, he x x.2], ?_, ?_⟩
  · rw [image_comp]
    exact e.isClosedMap _ hcl
  · rw [hX, image_comp, e.image_compl]

end Published3.Links
