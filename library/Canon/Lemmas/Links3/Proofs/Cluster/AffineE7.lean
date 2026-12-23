import Canon.Lemmas.Cluster.MutationClass.Exceptional
import Canon.PrincipalGraph.Dynkin

/-!
# The extended Dynkin diagram of type `E₇`

The list of edges `Cluster.MutationClass.affineE7Edges` names the vertices from the branch point
outwards; the official diagram `PointedGraph.affineDynkinE7` names them along its longest path.
-/

namespace Published3.Links.AffineE7

open Cluster.MutationClass

/-- The pointed graph on `n` vertices with a given list of edges and a given base vertex. -/
def graph {n : ℕ} (l : List Arc) (b : Fin n) : PointedGraph (Fin n) where
  adj i j := count l i j + count l j i
  adj_comm _ _ := add_comm _ _
  base := b

/-- **The diagram `Ẽ₇`.** The list of edges gives the official diagram, pointed at the end of an arm
with three edges. -/
theorem affineE7Edges_agreement :
    (graph affineE7Edges (4 : Fin 8)).Isomorphic PointedGraph.affineDynkinE7 :=
  ⟨⟨![3, 7, 2, 1, 0, 4, 5, 6], ![4, 3, 2, 0, 5, 6, 7, 1], by decide, by decide⟩, rfl, by decide⟩

end Published3.Links.AffineE7
