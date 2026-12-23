import Canon.Lemmas.Links2.SuThree.QuantumDimension
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.SmallIndexSubfactors.SuThree.Graph
import Canon.PrincipalGraph.Norm

/-!
# The graph of `su(3)` at level four and its weights

The connection of the subfactor of `su(3)` at level four is built over a graph with ten numbered
vertices, whose weights are quantum dimensions in the ring `ℤ[c]` with `c = 2 cos (π / 7)`.  The
graph is the official principal graph, with the Dynkin labels as vertices, its eigenvalue is the
norm of this graph, and the weights are its Perron–Frobenius vector.

## Main results

* `Published2.Links.SuThree.principalGraph_four_adj`: the edges.
* `Published2.Links.SuThree.start_iff`: the initial vertices.
* `Published2.Links.SuThree.graphNorm_principalGraph_four`: the eigenvalue.
* `Published2.Links.SuThree.perronVector_principalGraph_four`: the weights.
-/

open SmallIndexSubfactors.SuThree

namespace Published2.Links.SuThree

/-- The Dynkin labels of the numbered vertices. -/
noncomputable def label : Fin 10 ≃ SuThree.Vertex 4 :=
  .ofBijective
    (fun a =>
      ⟨![(0, 0), (1, 1), (3, 0), (0, 3), (2, 2), (1, 0), (0, 2), (2, 1), (1, 3), (4, 0)] a, by
        revert a
        decide⟩)
    (by decide)

/-- The edges of the official principal graph are those of the graph under the connection. -/
theorem principalGraph_four_adj (a b : Fin 10) :
    (SuThree.principalGraph 4).adj (label a) (label b) = if graph.adj a b then 1 else 0 := by
  revert a b
  decide

/-- The initial vertices are the labels of triality zero. -/
theorem start_iff (a : Fin 10) :
    graph.start a ↔ ((label a).1.1.val + 2 * (label a).1.2.val) % 3 = 0 := by
  revert a
  decide

/-- The weights are an eigenvector of the official principal graph. -/
theorem sum_principalGraph_four_adj_mul (l : SuThree.Vertex 4) :
    ∑ m, ((SuThree.principalGraph 4).adj l m : ℝ) * graph.μ (label.symm m) =
      graph.β * graph.μ (label.symm l) := by
  obtain ⟨a, rfl⟩ := label.surjective l
  rw [← label.sum_comp, label.symm_apply_apply, ← graph.sum_μ a]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [principalGraph_four_adj, label.symm_apply_apply]
  split_ifs <;> simp

/-- **The eigenvalue is the norm of the principal graph.** -/
theorem graphNorm_principalGraph_four :
    (SuThree.principalGraph 4).graphNorm = ENNReal.ofReal graph.β :=
  have : Nonempty (SuThree.Vertex 4) := ⟨label 0⟩
  FinsuppOpNorm.eq_ofReal_of_pos_eigenvector
    (fun l m => ((SuThree.principalGraph 4).adj l m : ℝ)) _ rfl (fun _ _ => Nat.cast_nonneg _)
    (fun l m => by rw [(SuThree.principalGraph 4).adj_comm]) (fun l => graph.μ (label.symm l))
    (fun _ => graph.μ_pos _) sum_principalGraph_four_adj_mul

/-- **The weights are the Perron–Frobenius vector of the principal graph.** -/
theorem perronVector_principalGraph_four (a : Fin 10) :
    PointedGraph.perronVector _ (SuThree.isConnected_principalGraph 4) (label a) = weight a := by
  have h0 : label.symm (SuThree.principalGraph 4).base = (0 : Fin 10) :=
    label.symm_apply_eq.2 rfl
  rw [PointedGraph.perronVector_eq _ (d := fun l => graph.μ (label.symm l))
    (fun _ => graph.μ_pos _) (by rw [h0]; exact map_one _) sum_principalGraph_four_adj_mul]
  exact congrArg weight (label.symm_apply_apply a)

end Published2.Links.SuThree
