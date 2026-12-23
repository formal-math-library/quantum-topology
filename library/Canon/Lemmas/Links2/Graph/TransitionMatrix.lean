import Canon.Lemmas.Links2.Graph.Edge
import Canon.Lemmas.Links2.Graph.GraphMap
import Canon.Published2.GraphMap.TransitionMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul

/-!
# Transition matrices of composites

The transition matrix of the identity is the identity matrix, that of a composite the product of
the matrices, and the entries of a column add up to the length of the image of its edge.
-/

namespace Published2.GraphMap

variable {V L W K U J : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} {Θ : LinkGraph U J}

open Classical in
/-- The entries of the transition matrix, by the path of an oriented edge. -/
theorem transitionMatrix_edge (f : GraphMap Γ Δ) (a : Graph.Edge Δ) (e : L) :
    f.transitionMatrix a (Graph.edge Γ e) = (f.onEdge e).countP fun k => Graph.edge Δ k = a := rfl

/-- The transition matrix of the identity is the identity matrix. -/
theorem transitionMatrix_id [DecidableEq (Graph.Edge Γ)] : (id Γ).transitionMatrix = 1 := by
  ext a b
  obtain ⟨e, rfl⟩ := Graph.edge_surjective Γ b
  rw [transitionMatrix_edge, Matrix.one_apply]
  simp [id, List.countP_cons, eq_comm]

open Classical in
/-- The number of times that the image of a path runs over an edge is the sum, over the edges of
the path, of the numbers of times that their images do. -/
theorem countP_mapPath [Fintype (Graph.Edge Γ)] (f : GraphMap Γ Δ) (a : Graph.Edge Δ)
    (p : List L) : (f.mapPath p).countP (fun k => Graph.edge Δ k = a) =
      ∑ b, f.transitionMatrix a b * p.countP fun e => Graph.edge Γ e = b := by
  induction p with
  | nil => simp [mapPath]
  | cons e p ih =>
    rw [mapPath_cons, List.countP_append, ih, ← transitionMatrix_edge]
    simp only [List.countP_cons, decide_eq_true_eq, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [add_comm]

/-- The transition matrix of a composite is the product of the transition matrices. -/
theorem transitionMatrix_comp [Fintype (Graph.Edge Δ)] (g : GraphMap Δ Θ) (f : GraphMap Γ Δ) :
    (g.comp f).transitionMatrix = g.transitionMatrix * f.transitionMatrix := by
  classical
  ext a b
  obtain ⟨e, rfl⟩ := Graph.edge_surjective Γ b
  rw [Matrix.mul_apply, transitionMatrix_edge]
  exact (countP_mapPath g a (f.onEdge e)).trans
    (Finset.sum_congr rfl fun b _ => by rw [transitionMatrix_edge])

/-- The entries of a column of the transition matrix add up to the length of the image of its
edge. -/
theorem sum_transitionMatrix [Fintype (Graph.Edge Δ)] (f : GraphMap Γ Δ) (e : L) :
    ∑ a, f.transitionMatrix a (Graph.edge Γ e) = (f.onEdge e).length := by
  classical
  simp only [transitionMatrix_edge]
  induction f.onEdge e with
  | nil => simp
  | cons k p ih => simp [List.countP_cons, Finset.sum_add_distrib, ih]

end Published2.GraphMap
