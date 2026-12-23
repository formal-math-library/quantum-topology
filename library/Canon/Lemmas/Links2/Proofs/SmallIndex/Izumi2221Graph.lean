/-
The graph, the eigenvalue and the weight of Izumi's connection.
-/
import Canon.Lemmas.Links2.PrincipalGraph.PerronVectorValues
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Graphs
import Canon.PrincipalGraph.IndexBelowFive
import Canon.PrincipalGraph.Norm

/-!
# The graph 2221 of Izumi's connection

The string graphs of Izumi's connection have the official graph `PointedGraph.izumi2221` as their
underlying graph. Their eigenvalue is the norm of the graph, and their weight is its
Perron–Frobenius vector.

## Main results

* `Published2.Links.Izumi2221.izumi2221_adj`, `izumi2221_adj_dualGraph`: the two string graphs.
* `Published2.Links.Izumi2221.graphNorm_izumi2221`: the eigenvalue.
* `Published2.Links.Izumi2221.perronVector_izumi2221`: the weight.
-/

open SmallIndexSubfactors.Izumi2221

namespace Published2.Links.Izumi2221

/-- The edges of the official graph are those of the string graph with the initial vertices
`0, 2, 4, 6`. -/
theorem izumi2221_adj (v w : Fin 8) :
    PointedGraph.izumi2221.adj v w = if graph.adj v w then 1 else 0 := by
  revert v w
  decide

/-- The edges of the official graph are those of the string graph with the initial vertices
`1, 3, 5, 7`. -/
theorem izumi2221_adj_dualGraph (v w : Fin 8) :
    PointedGraph.izumi2221.adj v w = if dualGraph.adj v w then 1 else 0 :=
  izumi2221_adj v w

/-- The weight is an eigenvector of the official graph. -/
theorem sum_izumi2221_adj_mul (v : Fin 8) :
    ∑ w, (PointedGraph.izumi2221.adj v w : ℝ) * weight w = β * weight v := by
  simp only [izumi2221_adj, ← sum_weight v]
  exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp

/-- **The eigenvalue is the norm of the graph.** -/
theorem graphNorm_izumi2221 : PointedGraph.izumi2221.graphNorm = ENNReal.ofReal β :=
  FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun w v ↦ (PointedGraph.izumi2221.adj w v : ℝ)) _ rfl
    (fun _ _ ↦ Nat.cast_nonneg _) (fun v w ↦ by rw [PointedGraph.izumi2221.adj_comm]) weight
    weight_pos sum_izumi2221_adj_mul

/-- The graph is connected. -/
theorem isConnected_izumi2221 : PointedGraph.izumi2221.IsConnected := by
  have h : ∀ v w, graph.adj v w → v ≠ w := by decide
  refine (SimpleGraph.connected_iff _).2 ⟨fun v w ↦ ?_, ⟨(0 : Fin 8)⟩⟩
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have hadj : ∀ a b, graph.adj a b → PointedGraph.izumi2221.adj a b ≠ 0 := by decide
  exact Relation.ReflTransGen.mono (fun a b hab ↦ ⟨h a b hab, Or.inl (hadj a b hab)⟩) v w
    (isConnected_graph v w)

/-- **The weight is the Perron–Frobenius vector of the graph.** -/
theorem perronVector_izumi2221 :
    PointedGraph.perronVector PointedGraph.izumi2221 isConnected_izumi2221 = weight :=
  PointedGraph.perronVector_eq _ weight_pos ((if_pos rfl).trans (map_one _)) sum_izumi2221_adj_mul

end Published2.Links.Izumi2221
