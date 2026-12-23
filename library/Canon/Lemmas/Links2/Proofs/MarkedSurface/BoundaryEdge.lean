/-
Boundary edges of marked surfaces: the notion used in the proofs and the official one.
-/
import Canon.Geometry.Manifold.BoundaryArc
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# Boundary edges of marked surfaces

The boundary edges of a marked surface in the proofs, `Canon.MarkedSurface.IsBoundaryEdge`, are the
official boundary arcs, `Manifold.IsBoundaryArc`, of the surface punctured along its marked points.

## Main results

* `Published2.Links.MarkedSurface.isBoundaryEdge_iff`: the boundary edges of a marked surface are
  its boundary arcs.
* `Published2.Links.MarkedSurface.boundaryEdgeEquiv`: the type of boundary edges used in the proofs
  is the type of official boundary arcs.
-/

open scoped Manifold

namespace Published2.Links.MarkedSurface

/-- A set of points of a marked surface is a boundary edge in the sense of the proofs exactly when
it is a boundary arc, in the official sense, of the surface punctured along its marked points. -/
theorem isBoundaryEdge_iff (S : Canon.MarkedSurface) (b : Set S) :
    S.IsBoundaryEdge b ↔ Manifold.IsBoundaryArc (𝓡∂ 2) (S.marked : Set S) b :=
  Iff.rfl

/-- The type of boundary edges of a marked surface in the proofs is the type of its official
boundary arcs; an edge corresponds to the arc with the same points. -/
def boundaryEdgeEquiv (S : Canon.MarkedSurface) :
    S.BoundaryEdge ≃ {b : Set S // Manifold.IsBoundaryArc (𝓡∂ 2) (S.marked : Set S) b} :=
  Equiv.subtypeEquivRight (isBoundaryEdge_iff S)

/-- Corresponding boundary edges have the same points. -/
@[simp] theorem coe_boundaryEdgeEquiv (S : Canon.MarkedSurface) (b : S.BoundaryEdge) :
    (boundaryEdgeEquiv S b : Set S) = b := rfl

end Published2.Links.MarkedSurface
