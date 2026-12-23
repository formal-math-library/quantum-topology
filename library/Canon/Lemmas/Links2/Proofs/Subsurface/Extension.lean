/-
Extension by the identity to the surface of a Heegaard splitting.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Extension
import Canon.Published2.Subsurface.Extension

/-!
# Extension by the identity to a Heegaard surface

For a compact surface `S` embedded in the surface `H₁ ∩ H₂` of a Heegaard splitting, the proofs
extend the homeomorphisms of `S` that fix the boundary of `S` to `H₁ ∩ H₂`.  The official extension
`Published2.Subsurface.extendHomeomorph` is for the homeomorphisms of a closed subspace that fix its
frontier.  For `S` the two notions agree.

## Main results

* `Published2.Links.Subsurface.preimage_frontier_range`: the boundary of `S` is its frontier.
* `Published2.Links.Subsurface.extendHomeomorph_eq`: the extensions agree.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.Subsurface

open FiniteTypeFoundations.Regluing (surfaceMap extendHomeomorph isClosedEmbedding_surfaceMap
  exists_surface_chart)

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M} {g : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S]
  {e : S → M} (he' : range e ⊆ H₁ ∩ H₂)

/-- A point of a surface embedded in the surface of a Heegaard splitting is on the frontier exactly
when it is a boundary point. -/
theorem preimage_frontier_range (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (he : IsEmbedding e) :
    surfaceMap he' ⁻¹' frontier (range (surfaceMap he')) = (𝓡∂ 2).boundary S := by
  have hc := isClosedEmbedding_surfaceMap he' he
  ext x
  have hY : Surface.IsPlanarAt (surfaceMap he' x) := exists_surface_chart hH _
  have hS : Surface.IsPlanarAt (⟨surfaceMap he' x, mem_range_self x⟩ :
      range (surfaceMap he')) ↔ (𝓡∂ 2).IsInteriorPoint x :=
    (Surface.isPlanarAt_homeomorph_iff hc.isEmbedding.toHomeomorph).trans
      (Surface.isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin)
  rw [ModelWithCorners.boundary, mem_ofPred_eq,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ← hS, mem_preimage,
    hc.isClosed_range.frontier_eq, mem_sdiff, and_iff_right (mem_range_self x)]
  exact not_congr ⟨fun h => hY.of_mem_interior h,
    fun h => mem_interior_iff_mem_nhds.2 (hY.mem_nhds_of_subtype (mem_range_self x) h)⟩

/-- **Extensions agree.**  The extension to the surface of a Heegaard splitting of a homeomorphism
`f` of an embedded surface that fixes the boundary is the official extension of `f` by the
identity. -/
theorem extendHomeomorph_eq [IsManifold (𝓡∂ 2) ∞ S]
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (he : IsEmbedding e)
    (f : Homeomorph.fixing ((𝓡∂ 2).boundary S)) :
    extendHomeomorph he' hH he f f.2 =
      Published2.Subsurface.extendHomeomorph (isClosedEmbedding_surfaceMap he' he)
        ⟨f, (preimage_frontier_range he' hH he).symm ▸ f.2⟩ :=
  rfl

end Published2.Links.Subsurface
