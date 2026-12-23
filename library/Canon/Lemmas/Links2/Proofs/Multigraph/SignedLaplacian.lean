import Canon.Lemmas.JonesCounting.TaitTables
import Canon.Published2.Graph.MatrixTree

/-!
# The signed Laplacian of a list of edges

The proofs on the complexity of the Jones polynomial compute the entries of a signed Laplacian from
a list of edges with signs. They are the entries of the Laplacian matrix of this multigraph, with
the signs as weights: `Published2.Links.Multigraph.lapEntry_eq`.
-/

namespace Published2.Links.Multigraph

/-- **Signed Laplacians agree.** The entry computed from a list of edges, each with a bit, is the
entry of the Laplacian matrix of the multigraph of these edges, where the weight of an edge is `1`
or `-1` according to its bit. -/
theorem lapEntry_eq (es : List (ℕ × ℕ × Bool)) (i j : ℕ) :
    JonesCounting.lapEntry es i j =
      DirectedMultigraph.laplacian (fun k : Fin es.length => es[k].1) (fun k => es[k].2.1)
        (fun k => if es[k].2.2 then (1 : ℤ) else -1) i j := by
  refine (Fin.sum_univ_fun_getElem es _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp only [DirectedMultigraph.incidence, Matrix.of_apply, Fin.getElem_fin]
  ring

end Published2.Links.Multigraph
