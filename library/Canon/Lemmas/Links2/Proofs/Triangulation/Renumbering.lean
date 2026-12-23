import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Embedding
import Canon.Published2.Triangulation.SimplicialMap

/-!
# Simplicial embeddings that renumber the vertices

In the proof that the one-loop torsion is invariant, a map between two triangulated spaces
renumbers the barycentric coordinates of every point by an order embedding of the vertices. This
means that it is simplicial, with this embedding as its map of the vertices.

## Main results

* `Published2.Links.Triangulation.isRenumberingOver_iff`
-/

namespace Published2.Links.Triangulation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (T : TriangulationB X)
  (D : TriangulationB Y)

/-- **Simplicial embeddings.**  For every order embedding of the vertices, a continuous map
renumbers the barycentric coordinates if and only if it is the official simplicial map with this map
of the vertices. -/
theorem isRenumberingOver_iff (e : Fin T.numVertices ↪o Fin D.numVertices) (h : C(X, Y)) :
    SpineCalculus.Singular.IsRenumberingOver T D e h ↔
      Published2.Triangulation.IsSimplicialMap T D e h := by
  refine forall_congr' fun x => funext_iff.trans (forall_congr' fun w =>
    iff_of_eq (congrArg (Triangulation.barycentricCoord D (h x) w = ·) ?_))
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ => ite_congr rfl (fun _ => rfl) fun _ => rfl

end Published2.Links.Triangulation
