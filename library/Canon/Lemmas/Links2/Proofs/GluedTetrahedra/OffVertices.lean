/-
Glued tetrahedra without their vertices: the space of the proofs and the official one.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GapShear
import Canon.Topology.ThreeManifold.IdealTriangulation

/-!
# Glued tetrahedra without their vertices

The space of the proofs obtained from tetrahedra glued along their faces by removing the vertices is
the complement of the official set of the ideal vertices, for every gluing.

## Main results

* `Published2.Links.GluedTetrahedra.offVertices_eq_compl_idealVertices`
-/

namespace Published2.Links.GluedTetrahedra

/-- For every gluing of tetrahedra, the glued space without the vertices in the sense of the proofs
is the complement of the official ideal vertices: the space underlying an ideal triangulation. -/
theorem offVertices_eq_compl_idealVertices {τ : Type} (G : TetrahedralGluing τ) :
    G.offVertices = G.idealVerticesᶜ :=
  rfl

end Published2.Links.GluedTetrahedra
