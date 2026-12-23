/-
The extended Haagerup graphs of the proofs and the official pair of pointed graphs.
-/
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.TableData
import Canon.PrincipalGraph.Norm

/-!
# The extended Haagerup graphs

The construction of the extended Haagerup subfactor uses the graphs of the pair in two forms:
`SmallIndexSubfactors.ExtendedHaagerup.dualGraph` is the second graph with a class of initial
vertices and Perron–Frobenius weights, and `SmallIndexSubfactors.ExtendedHaagerup.neighbours` lists
the neighbours in the first graph.  The official pair of pointed graphs is
`PointedGraph.extendedHaagerup` and `PointedGraph.extendedHaagerupDual`.

## Main statements

* `Published2.Links.ExtendedHaagerup.pointedGraph_dualGraph`: `dualGraph` with the vertex `0` is
  the official pointed graph.
* `Published2.Links.ExtendedHaagerup.start_dualGraph_iff`,
  `Published2.Links.ExtendedHaagerup.graphNorm_extendedHaagerupDual`,
  `Published2.Links.ExtendedHaagerup.eq_μ_dualGraph`: its initial vertices, eigenvalue and weights
  are determined by the official pointed graph.
* `Published2.Links.ExtendedHaagerup.neighbours_eq`: the list `neighbours`.
-/

open SmallIndexSubfactors Subfactor

namespace Published2.Links.ExtendedHaagerup

section StringGraph

variable (K : StringGraph)

/-- The pointed graph of a string graph and one of its vertices: adjacent vertices are joined by
one edge. -/
def pointedGraph (b : K.V) : PointedGraph K.V :=
  PointedGraph.ofSimpleGraph
    { Adj := K.adj
      symm := ⟨fun _ _ => K.adj_symm⟩
      loopless := ⟨fun _ h => iff_not_self (K.start_iff_not h)⟩ } b

/-- The edge counts of the pointed graph of a string graph. -/
theorem pointedGraph_adj (b v w : K.V) :
    (pointedGraph K b).adj v w = if K.adj v w then 1 else 0 :=
  SimpleGraph.adjMatrix_apply ..

/-- The norm of the pointed graph of a string graph is the eigenvalue of the weight. -/
theorem graphNorm_pointedGraph (b : K.V) :
    (pointedGraph K b).graphNorm = ENNReal.ofReal K.β := by
  have : Nonempty K.V := ⟨b⟩
  refine FinsuppOpNorm.eq_ofReal_of_pos_eigenvector
    (fun w v => ((pointedGraph K b).adj w v : ℝ)) _ rfl
    (fun _ _ => Nat.cast_nonneg _) (fun v w => by rw [(pointedGraph K b).adj_comm]) K.μ K.μ_pos
    fun v => ?_
  rw [← K.sum_μ v]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pointedGraph_adj]
  split_ifs <;> simp

/-- A vertex which a walk of length `k` joins to a vertex that is not initial is initial exactly
if `k` is odd. -/
theorem start_iff_odd {b v : K.V} (hb : ¬ K.start b) {k : ℕ}
    (h : (Matrix.of (pointedGraph K b).adj ^ k) b v ≠ 0) : K.start v ↔ Odd k := by
  induction k generalizing v with
  | zero =>
    obtain rfl : b = v := by
      by_contra hbv
      exact h (by rw [pow_zero, Matrix.one_apply_ne hbv])
    simpa using hb
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hwv : K.adj w v := by
      by_contra hn
      exact hw (by rw [Matrix.of_apply, pointedGraph_adj, if_neg hn, mul_zero])
    rw [K.start_iff_not (K.adj_symm hwv), ih (left_ne_zero_of_mul hw), Nat.odd_add_one]

variable {K}

/-- On a connected string graph every positive eigenvector of the adjacency matrix is a multiple of
the weight. -/
theorem mul_μ_eq (hK : K.IsConnected) {x : K.V → ℝ} (hx : ∀ a, 0 < x a) {c : ℝ}
    (h : ∀ a, ∑ b, (if K.adj a b then x b else 0) = c * x a) (o a : K.V) :
    x a * K.μ o = x o * K.μ a := by
  have : Nonempty K.V := ⟨o⟩
  -- the two eigenvalues are equal
  obtain rfl : c = K.β := by
    have h1 : ∑ a, K.μ a * ∑ b, (if K.adj a b then x b else 0) =
        ∑ a, x a * ∑ b, (if K.adj a b then K.μ b else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : K.adj a b
      · rw [if_pos hab, if_pos (K.adj_symm hab), mul_comm]
      · rw [if_neg hab, if_neg fun hba => hab (K.adj_symm hba), mul_zero, mul_zero]
    simp only [h, K.sum_μ] at h1
    have h2 : c * ∑ a, K.μ a * x a = K.β * ∑ a, K.μ a * x a := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact (Finset.sum_congr rfl fun a _ => by ring).trans
        (h1.trans (Finset.sum_congr rfl fun a _ => by ring))
    exact mul_right_cancel₀
      (Finset.sum_pos (fun a _ => mul_pos (K.μ_pos a) (hx a)) Finset.univ_nonempty).ne' h2
  -- the vertex at which the quotient of the two vectors is least
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun a => x a / K.μ a)
    Finset.univ_nonempty
  have hle : ∀ b, 0 ≤ x b * K.μ m - x m * K.μ b := fun b => by
    have := hm b (Finset.mem_univ b)
    rw [div_le_div_iff₀ (K.μ_pos m) (K.μ_pos b)] at this
    exact sub_nonneg.2 this
  have key : ∀ a, x a * K.μ m - x m * K.μ a = 0 := fun a => by
    induction hK m a with
    | refl => ring
    | @tail b c _ hbc ih =>
      have hsum : ∑ d, (if K.adj b d then x d * K.μ m - x m * K.μ d else 0) = 0 := by
        have e : ∀ d, (if K.adj b d then x d * K.μ m - x m * K.μ d else 0) =
            (if K.adj b d then x d else 0) * K.μ m - x m * (if K.adj b d then K.μ d else 0) :=
          fun d => by split_ifs <;> ring
        rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, h, K.sum_μ]
        linear_combination K.β * ih
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => by
        split_ifs
        exacts [hle d, le_rfl]).1 hsum c (Finset.mem_univ c)
      rwa [if_pos hbc] at h0
  refine mul_right_cancel₀ (K.μ_pos m).ne' ?_
  linear_combination K.μ o * key a - K.μ a * key o

end StringGraph

/-- Two pointed graphs with the same edge counts and base vertices are equal. -/
theorem pointedGraph_ext {V : Type*} {G H : PointedGraph V} (h : ∀ v w, G.adj v w = H.adj v w)
    (hb : G.base = H.base) : G = H := by
  obtain ⟨A, _, b⟩ := G
  obtain ⟨B, _, c⟩ := H
  obtain rfl : A = B := funext fun v => funext fun w => h v w
  obtain rfl : b = c := hb
  rfl

/-- The second extended Haagerup graph of the proofs, with the vertex `0` as base, is the second
graph of the official extended Haagerup pair. -/
theorem pointedGraph_dualGraph :
    pointedGraph ExtendedHaagerup.dualGraph (0 : Fin 12) = PointedGraph.extendedHaagerupDual := by
  refine pointedGraph_ext (V := Fin 12) (fun v w => ?_) rfl
  rw [pointedGraph_adj]
  revert v w
  decide +kernel

/-- The initial vertices of the second extended Haagerup graph of the proofs are those which walks
of odd length join to the base vertex of the official graph. -/
theorem start_dualGraph_iff {k : ℕ} {v : Fin 12}
    (h : (Matrix.of PointedGraph.extendedHaagerupDual.adj ^ k)
      PointedGraph.extendedHaagerupDual.base v ≠ 0) :
    ExtendedHaagerup.dualGraph.start v ↔ Odd k := by
  rw [← pointedGraph_dualGraph] at h
  exact start_iff_odd ExtendedHaagerup.dualGraph (b := (0 : Fin 12)) (by decide +kernel) h

/-- The eigenvalue of the second extended Haagerup graph of the proofs is the norm of the official
graph. -/
theorem graphNorm_extendedHaagerupDual :
    PointedGraph.extendedHaagerupDual.graphNorm =
      ENNReal.ofReal ExtendedHaagerup.dualGraph.β := by
  rw [← pointedGraph_dualGraph, graphNorm_pointedGraph]

/-- The weights of the second extended Haagerup graph of the proofs are the positive eigenvector of
the adjacency matrix of the official graph with the entry `1` at the base vertex. -/
theorem eq_μ_dualGraph {x : Fin 12 → ℝ} (hx : ∀ v, 0 < x v)
    (h1 : x PointedGraph.extendedHaagerupDual.base = 1) {c : ℝ}
    (h : ∀ v, ∑ w, (PointedGraph.extendedHaagerupDual.adj v w : ℝ) * x w = c * x v) :
    x = ExtendedHaagerup.dualGraph.μ := by
  have hK : ExtendedHaagerup.dualGraph.IsConnected :=
    AsaedaHaagerup.isConnected_of_rank _ (0 : Fin 12)
      (![0, 0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 8] : Fin 12 → Fin 12)
      (![0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 9] : Fin 12 → ℕ) (by decide +kernel)
  have hμ : ExtendedHaagerup.dualGraph.μ (0 : Fin 12) = 1 := by
    simp [ExtendedHaagerup.weightOf, ExtendedHaagerup.isDualEvenVertex,
      ExtendedHaagerup.dualWeightTable, ExtendedHaagerup.polyValue]
  funext a
  have := mul_μ_eq hK hx (c := c) (fun v => (Finset.sum_congr rfl fun w _ => ?_).trans (h v))
    (0 : Fin 12) a
  · rwa [hμ, mul_one, show x (0 : Fin 12) = 1 from h1, one_mul] at this
  · rw [← pointedGraph_dualGraph, pointedGraph_adj]
    split_ifs <;> simp

/-- The list of neighbours of the proofs holds, for each vertex of the first graph of the official
extended Haagerup pair, the adjacent vertices in increasing order; it is empty for the numbers that
are no vertices. -/
theorem neighbours_eq :
    (∀ v : Fin 14, ExtendedHaagerup.neighbours v =
      ((List.finRange 14).filter fun w => PointedGraph.extendedHaagerup.adj v w = 1).map
        Fin.val) ∧
      ∀ n, 14 ≤ n → ExtendedHaagerup.neighbours n = [] := by
  refine ⟨by decide +kernel, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Two vertices of the first graph of the official extended Haagerup pair are joined by one edge
if the second is in the list of neighbours of the first, and by none otherwise. -/
theorem extendedHaagerup_adj (v w : Fin 14) :
    PointedGraph.extendedHaagerup.adj v w =
      if (w : ℕ) ∈ ExtendedHaagerup.neighbours v then 1 else 0 := by
  revert v w
  decide +kernel

end Published2.Links.ExtendedHaagerup
