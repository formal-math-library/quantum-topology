import Canon.Analysis.VonNeumannAlgebra.Subfactor.Haagerup
import Canon.Lemmas.Links2.Proofs.ExtendedHaagerup.Graphs
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Graphs
import Canon.PrincipalGraph.AsaedaHaagerup

/-!
# The second graph of the Asaeda–Haagerup pair

The proofs tabulate the adjacency of the second graph of the Asaeda–Haagerup pair on the numbers of
its vertices, and give the graph a class of initial vertices and a Perron–Frobenius weight. The
official graph is a pointed graph, which the library states twice. The two official statements are
equal, the proofs' table and graph have exactly its edges, and the rest of the proofs' graph is
determined by the official one.

## Main statements

* `pointedGraph_asaedaHaagerupDual`: the proofs' graph with the vertex `0` is the official one.
* `start_asaedaHaagerupDual_iff`, `graphNorm_asaedaHaagerupDual`, `eq_μ_asaedaHaagerupDual`: its
  initial vertices, eigenvalue and weights in terms of the official graph.
* `asaedaHaagerupDual_adj`: the edges of the official graph in terms of the table.
-/

open Subfactor

namespace Published2.Links.Subfactor

/-- The second Asaeda–Haagerup graph of the proofs, with the vertex `0` as base, is the second
graph of the official Asaeda–Haagerup pair. -/
theorem pointedGraph_asaedaHaagerupDual :
    ExtendedHaagerup.pointedGraph AsaedaHaagerup.dualGraph (0 : Fin 12) =
      PointedGraph.asaedaHaagerupDual := by
  refine ExtendedHaagerup.pointedGraph_ext (V := Fin 12) (fun v w => ?_) rfl
  rw [ExtendedHaagerup.pointedGraph_adj]
  revert v w
  decide +kernel

/-- The initial vertices of the second Asaeda–Haagerup graph of the proofs are those which walks
of odd length join to the base vertex of the official graph. -/
theorem start_asaedaHaagerupDual_iff {k : ℕ} {v : Fin 12}
    (h : (Matrix.of PointedGraph.asaedaHaagerupDual.adj ^ k)
      PointedGraph.asaedaHaagerupDual.base v ≠ 0) :
    AsaedaHaagerup.dualGraph.start v ↔ Odd k := by
  rw [← pointedGraph_asaedaHaagerupDual] at h
  exact ExtendedHaagerup.start_iff_odd AsaedaHaagerup.dualGraph (b := (0 : Fin 12))
    (by decide +kernel) h

/-- The eigenvalue of the second Asaeda–Haagerup graph of the proofs is the norm of the official
graph. -/
theorem graphNorm_asaedaHaagerupDual :
    PointedGraph.asaedaHaagerupDual.graphNorm = ENNReal.ofReal AsaedaHaagerup.dualGraph.β := by
  rw [← pointedGraph_asaedaHaagerupDual, ExtendedHaagerup.graphNorm_pointedGraph]

/-- The weights of the second Asaeda–Haagerup graph of the proofs are the positive eigenvector of
the adjacency matrix of the official graph with the entry `4` at the base vertex. -/
theorem eq_μ_asaedaHaagerupDual {x : Fin 12 → ℝ} (hx : ∀ v, 0 < x v)
    (h4 : x PointedGraph.asaedaHaagerupDual.base = 4) {c : ℝ}
    (h : ∀ v, ∑ w, (PointedGraph.asaedaHaagerupDual.adj v w : ℝ) * x w = c * x v) :
    x = AsaedaHaagerup.dualGraph.μ := by
  have hK : AsaedaHaagerup.dualGraph.IsConnected :=
    AsaedaHaagerup.isConnected_of_rank _ (0 : Fin 12)
      (![0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 6] : Fin 12 → Fin 12)
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 6, 7] : Fin 12 → ℕ) (by decide +kernel)
  have hμ : AsaedaHaagerup.dualGraph.μ (0 : Fin 12) = 4 := by
    have h17 : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
    have h0 : AsaedaHaagerup.dualGraph.μ (0 : Fin 12) =
        AsaedaHaagerup.β * (AsaedaHaagerup.β * AsaedaHaagerup.toReal ⟨5, -1⟩) := rfl
    rw [h0, ← mul_assoc, AsaedaHaagerup.β_mul_self, AsaedaHaagerup.toReal_apply]
    push_cast
    linear_combination (-1 / 2) * h17
  funext a
  have := ExtendedHaagerup.mul_μ_eq hK hx (c := c)
    (fun v => (Finset.sum_congr rfl fun w _ => ?_).trans (h v)) (0 : Fin 12) a
  · rw [hμ, show x (0 : Fin 12) = 4 from h4, mul_comm] at this
    exact mul_left_cancel₀ four_ne_zero this
  · rw [← pointedGraph_asaedaHaagerupDual, ExtendedHaagerup.pointedGraph_adj]
    split_ifs <;> simp

/-- The two official statements of the second Asaeda–Haagerup graph are equal. -/
theorem asaedaHaagerupDual_eq :
    SimpleGraph.asaedaHaagerupDual = PointedGraph.asaedaHaagerupDual :=
  rfl

/-- Two vertices of the official second Asaeda–Haagerup graph are joined by one edge if the proofs'
table has an entry for their numbers, and by none otherwise. -/
theorem asaedaHaagerupDual_adj (v w : Fin 12) :
    SimpleGraph.asaedaHaagerupDual.adj v w =
      if AsaedaHaagerup.dualAdjTable v w then 1 else 0 := by
  revert v w
  decide +kernel

end Published2.Links.Subfactor
