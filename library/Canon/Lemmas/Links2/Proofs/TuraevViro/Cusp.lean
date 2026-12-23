import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.ThreeDIndex.CuspTriangulation

/-!
# Vertex classes of glued tetrahedra

The proofs on the 3D index take the classes of the vertices of the tetrahedra under the gluings.
These are the cusps of the triangulation.

## Main results

* `Published2.Links.TuraevViro.vertexClassEquiv`: vertex classes are cusps.
-/

namespace Published2.Links.TuraevViro

open _root_.TuraevViro GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **Vertex classes are cusps.** The classes of the vertices of the tetrahedra under the gluings
are the cusps of the triangulation. -/
def vertexClassEquiv : T.VertexClass ≃ T.Cusp :=
  Equiv.refl _

/-- The class of a vertex of a tetrahedron is the cusp of that vertex. -/
theorem vertexClassEquiv_mk (t : T.Tet) (a : Fin 4) :
    vertexClassEquiv (T := T) (Quot.mk _ (t, a)) = T.cuspAt t a :=
  rfl

end Published2.Links.TuraevViro
