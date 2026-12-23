/-
Triangulations and their closed simplices: the notions of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.NormalSurface.Triangulation

/-!
# Triangulations and their closed simplices

A triangulation of the proofs, `Canon.Triangulation`, and an official one, `TriangulationB`, are
both a finite simplicial complex on numbered vertices with a homeomorphism from its standard
realisation.  They correspond one to one, and the closed simplex that a set of vertices spans in
the triangulated space is the same for both.

## Main results

* `Published2.Links.Triangulation.equiv`: the two notions of a triangulation.
* `Published2.Links.Triangulation.simplex_equiv`: the two notions of a closed simplex.
-/

namespace Published2.Links.Triangulation

variable {X : Type*} [TopologicalSpace X]

/-- The triangulations of the proofs and the official ones correspond one to one: both consist of
a finite simplicial complex on numbered vertices and a homeomorphism from its realisation. -/
def equiv : Canon.Triangulation X ≃ TriangulationB X where
  toFun T := T.toTriangulationB (Homeomorph.refl X)
  invFun T := T.toOther (Homeomorph.refl X)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding triangulations have the same number of vertices. -/
theorem numVertices_equiv (T : Canon.Triangulation X) :
    (equiv T).numVertices = T.numVertices :=
  rfl

/-- Corresponding triangulations have the same simplicial complex. -/
theorem complex_equiv (T : Canon.Triangulation X) : (equiv T).complex = T.complex :=
  rfl

/-- **Closed simplices.**  In every triangulation and for every set `s` of vertices, the closed
subset of the triangulated space that the proofs call the simplex of `s` is the official one. -/
theorem simplex_equiv (T : Canon.Triangulation X) (s : Finset (Fin T.numVertices)) :
    (equiv T).simplex s = T.simplex s :=
  rfl

end Published2.Links.Triangulation
