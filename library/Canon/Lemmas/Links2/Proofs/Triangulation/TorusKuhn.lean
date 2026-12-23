/-
The tetrahedra of the unit cube in the fundamental cycle of the flat torus are those of Kuhn.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Cycle
import Canon.Published3.Topology.KuhnTriangulation

/-!
# The Kuhn triangulation of the cube: the two lists of vertices agree

## Main results

* `Published2.Links.Kuhn.kuhnVertices_eq`
-/

namespace Published2.Links.Kuhn

/-- The vertices of the tetrahedron of the unit cube that belongs to a permutation, in the
construction of the fundamental cycle of the flat torus, are the official vertices of the Kuhn
triangulation of `[0, 1]³`, read as real points, for all permutations. -/
theorem kuhnVertices_eq (π : Equiv.Perm (Fin 3)) (k : Fin 4) (i : Fin 3) :
    Canon.FlatTorus.kuhnVertices π k i = (Published3.kuhnVertex π k i : ℝ) := by
  unfold Canon.FlatTorus.kuhnVertices Published3.kuhnVertex
  rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
  rfl

end Published2.Links.Kuhn
