/-
Interior edges of an ideal triangulation of a marked surface.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EdgeBands
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# Interior edges

An edge of an ideal triangulation of a marked surface is interior when it runs in the interior of
the surface (`Canon.IdealTriangulation.InteriorEdge`).  In the triangulation of the punctured
surface by glued ideal triangles with the same edges these are the edges that are two sides, not one
(`Surface.IdealTriangulation.IsInteriorEdge`).

## Main results

* `Published2.Links.IdealTriangulation.isInteriorEdge_toOfficial_iff`: the interior edges are the
  same for all triangulations.
* `Published2.Links.IdealTriangulation.interiorEdgeEquiv`: the two types of interior edges.
* `Published2.Links.IdealTriangulation.image_interiorEdgeSet_toOfficial`: the unions of the interior
  edges.
-/

open Set

namespace Published2.Links.IdealTriangulation

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- For every ideal triangulation of a marked surface an edge runs in the interior of the surface if
and only if it is an interior edge of the triangulation of the punctured surface with the same
edges: one that is not a side only once. -/
theorem isInteriorEdge_toOfficial_iff (e : Fin T.numEdges) :
    (toOfficial T).IsInteriorEdge e ↔ (T.edge e).IsInterior := by
  have h1 : (toOfficial T).IsBoundaryEdge e ↔
      {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = e}.ncard = 1 := by
    rw [Surface.IdealTriangulation.IsBoundaryEdge, toOfficial_side, Set.ncard_eq_one]
    exact ⟨fun ⟨p, hp, hu⟩ => ⟨p, Set.ext fun q => ⟨hu q, fun hq => hq ▸ hp⟩⟩,
      fun ⟨p, hp⟩ => ⟨p, hp.superset rfl, fun q hq => hp.subset hq⟩⟩
  rw [Surface.IdealTriangulation.IsInteriorEdge, h1]
  constructor
  · exact fun h => (T.edge e).isInterior_or_isBoundary.resolve_right fun hb =>
      h (T.ncard_boundary e hb)
  · intro h
    rw [T.ncard_interior e h]
    decide

/-- The interior edges of a triangulation of a marked surface are those of the triangulation of the
punctured surface with the same edges. -/
def interiorEdgeEquiv :
    T.InteriorEdge ≃ {e : Fin T.numEdges // (toOfficial T).IsInteriorEdge e} :=
  Equiv.subtypeEquivRight fun e => (isInteriorEdge_toOfficial_iff T e).symm

/-- The correspondence of the interior edges keeps the number of an edge. -/
theorem coe_interiorEdgeEquiv (e : T.InteriorEdge) :
    (interiorEdgeEquiv T e : Fin T.numEdges) = e :=
  rfl

/-- The union of the interior edges is the same for the two triangulations. -/
theorem image_interiorEdgeSet_toOfficial :
    Subtype.val '' (toOfficial T).interiorEdgeSet = ⋃ e : T.InteriorEdge, (T.edge e).inner := by
  rw [Surface.IdealTriangulation.interiorEdgeSet, image_iUnion,
    ← (interiorEdgeEquiv T).surjective.iUnion_comp]
  exact iUnion_congr fun e => image_edgeSet_toOfficial T e

end Published2.Links.IdealTriangulation
