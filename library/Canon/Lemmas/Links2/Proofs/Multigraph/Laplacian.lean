import Canon.Lemmas.Combinatorics.MatrixTree
import Canon.Published2.Graph.MatrixTree

/-!
# The matrices of the matrix-tree theorem

The proof of the matrix-tree theorem has its own incidence numbers and its own weighted Laplacian of
a finite multigraph. They are the incidence matrix and the Laplacian matrix of the multigraph.

## Main results

* `Published2.Links.Multigraph.incidence_eq`
* `Published2.Links.Multigraph.laplacian_eq`
-/

namespace Published2.Links.Multigraph

variable {V E R : Type*} [DecidableEq V] [CommRing R] (s t : E → V)

/-- **Incidence matrices agree.** The entry of the incidence matrix at a vertex and an edge is the
incidence number of the vertex in the edge, in every commutative ring. -/
theorem incidence_eq (v : V) (e : E) :
    DirectedMultigraph.incidence R s t v e = (MatrixTree.inc s t v e : R) := by
  simp [DirectedMultigraph.incidence, MatrixTree.inc]

/-- **Laplacian matrices agree.** The Laplacian matrix of a finite multigraph with weights on its
edges is the weighted Laplacian of the proof of the matrix-tree theorem. -/
theorem laplacian_eq [Fintype E] (w : E → R) :
    DirectedMultigraph.laplacian s t w = MatrixTree.laplacian s t w := by
  ext i j
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [incidence_eq, incidence_eq, Int.cast_mul]
  ring

end Published2.Links.Multigraph
