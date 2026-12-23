import Canon.Lemmas.Links2.PrincipalGraph.PerronVectorValues
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.SmallIndexSubfactors.SpinOne.Connection
import Canon.PrincipalGraph.Norm

/-!
# The path with six vertices and its weights

The connection of spin one is built over the path with six vertices, whose weights are quantum
integers in the ring `ℤ[c]` with `c = 2 cos (π / 7)`.  The path is the official Dynkin diagram `A₆`,
its eigenvalue is the norm of this graph, and the weights are its Perron–Frobenius vector.

## Main results

* `Published2.Links.SpinOne.dynkinTypeA_six_adj`: the edges.
* `Published2.Links.SpinOne.graphNorm_dynkinTypeA_six`: the eigenvalue.
* `Published2.Links.SpinOne.perronVector_dynkinTypeA_six`: the weights.
-/

open SmallIndexSubfactors.SpinOne

namespace Published2.Links.SpinOne

/-- The edges of the official diagram `A₆` are those of the path under the connection. -/
theorem dynkinTypeA_six_adj (v w : Fin 6) :
    (PointedGraph.dynkinTypeA 6).adj v w = if graph.adj v w then 1 else 0 := by
  revert v w
  decide

/-- The weights are an eigenvector of the official diagram. -/
theorem sum_dynkinTypeA_six_adj_mul (v : Fin 6) :
    ∑ w, ((PointedGraph.dynkinTypeA 6).adj v w : ℝ) * graph.μ w = graph.β * graph.μ v := by
  simp only [dynkinTypeA_six_adj, ← graph.sum_μ v]
  exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp

/-- **The eigenvalue is the norm of the diagram.** -/
theorem graphNorm_dynkinTypeA_six :
    (PointedGraph.dynkinTypeA 6).graphNorm = ENNReal.ofReal graph.β :=
  FinsuppOpNorm.eq_ofReal_of_pos_eigenvector
    (fun w v ↦ ((PointedGraph.dynkinTypeA 6).adj w v : ℝ)) _ rfl (fun _ _ ↦ Nat.cast_nonneg _)
    (fun v w ↦ by rw [(PointedGraph.dynkinTypeA 6).adj_comm]) graph.μ graph.μ_pos
    sum_dynkinTypeA_six_adj_mul

/-- **The weights are the Perron–Frobenius vector of the diagram `A₆`.** -/
theorem perronVector_dynkinTypeA_six (v : Fin 6) :
    PointedGraph.perronVector _ (PointedGraph.isConnected_dynkinTypeA 6) v =
      value (weightTable v) :=
  congrFun (PointedGraph.perronVector_eq (PointedGraph.isConnected_dynkinTypeA 6) graph.μ_pos
    (map_one value) sum_dynkinTypeA_six_adj_mul) v

end Published2.Links.SpinOne
