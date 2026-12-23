import Canon.Lemmas.Cluster.MutationClass.Exceptional
import Canon.PrincipalGraph.Dynkin

/-!
# The edge lists of the affine diagrams of types `E₆` and `E₈`

The proof that the exceptional quivers have finite mutation classes lists the edges of the extended
Dynkin diagrams of `E₆` and `E₈`. The graphs with these edges are the official ones, in the
library's two forms: `PointedGraph.affineDynkinE6`, `PointedGraph.affineDynkinE8` and the diagrams
`Cluster.ExceptionalType.graph` of the exceptional quivers.

## Main results

* `Published2.Links.AffineDynkin.affineE6`, `Published2.Links.AffineDynkin.affineE8`.
-/

namespace Published2.Links.AffineDynkin

open Cluster.MutationClass

/-- The graph on `n + 1` vertices whose edges are the entries of a list of arcs, each as often as
its multiplicity says and without its direction. -/
def arcGraph (n : ℕ) (l : List Arc) : PointedGraph (Fin (n + 1)) where
  adj v w := (l.map fun a =>
    if (a.1 = v.val ∧ a.2.1 = w.val) ∨ (a.1 = w.val ∧ a.2.1 = v.val) then a.2.2 else 0).sum
  adj_comm v w := by simp only [or_comm]
  base := 0

/-- The edges listed in the proof for the affine type `E₆` are those of the official extended Dynkin
diagram of `E₆`. -/
theorem affineE6 :
    PointedGraph.UnderlyingIsomorphic PointedGraph.affineDynkinE6 (arcGraph 6 affineE6Edges) := by
  refine ⟨⟨![2, 1, 0, 3, 4, 5, 6], ![2, 1, 0, 3, 4, 5, 6], by decide, by decide⟩, ?_⟩
  decide

/-- The edges listed in the proof for the affine type `E₈` are those of the official extended Dynkin
diagram of `E₈`. -/
theorem affineE8 :
    PointedGraph.UnderlyingIsomorphic PointedGraph.affineDynkinE8 (arcGraph 8 affineE8Edges) := by
  refine ⟨⟨![8, 7, 6, 5, 4, 0, 2, 3, 1], ![5, 8, 6, 7, 4, 3, 2, 1, 0], by decide, by decide⟩, ?_⟩
  decide

/-- The edges listed in the proof for the affine type `E₆` are also those of the official diagram of
the exceptional quivers of this type, with the same numbers for the vertices. -/
theorem graph_affineE6 :
    Cluster.ExceptionalType.graph .affineE₆ = Matrix.of (arcGraph 6 affineE6Edges).adj := by
  have h : ∀ i j : Fin 7, Cluster.ExceptionalType.affineE₆.edges.count (i.val, j.val) +
      Cluster.ExceptionalType.affineE₆.edges.count (j.val, i.val) =
        (arcGraph 6 affineE6Edges).adj i j := by decide
  exact Matrix.ext h

/-- The edges listed in the proof for the affine type `E₈` are also those of the official diagram of
the exceptional quivers of this type, with the same numbers for the vertices. -/
theorem graph_affineE8 :
    Cluster.ExceptionalType.graph .affineE₈ = Matrix.of (arcGraph 8 affineE8Edges).adj := by
  have h : ∀ i j : Fin 9, Cluster.ExceptionalType.affineE₈.edges.count (i.val, j.val) +
      Cluster.ExceptionalType.affineE₈.edges.count (j.val, i.val) =
        (arcGraph 8 affineE8Edges).adj i j := by decide
  exact Matrix.ext h

end Published2.Links.AffineDynkin
