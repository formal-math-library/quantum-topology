import Canon.Lemmas.Links2.Paragroup.StringAlgebra
import Canon.Published2.Paragroup.ProductConnection
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Weights and biunitary connections

Two graphs with a biunitary connection have the same Perron–Frobenius eigenvalue.

## Main results

* `Published2.Paragroup.BiunitaryConnection.eigenvalue_eq`
* `Published2.Paragroup.BiunitaryConnection.one_le_dim`
-/

namespace Published2.Paragroup

theorem WeightedGraph.sum_adj {V : Type} [Fintype V] (K : WeightedGraph V) (v : V) :
    ∑ w, (K.graph.adj v w : ℝ) * K.weight w = K.eigenvalue * K.weight v := by
  rw [← K.sum_weight, finsum_edgeTo K.graph K.weight v Finset.univ fun w _ => Finset.mem_univ w]

namespace BiunitaryConnection

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

variable {K : WeightedGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K L)

/-- There are equally many paths either way around the square. -/
theorem card_paths_eq (a : V) (d : W) :
    ∑ c, Fintype.card (α.Edge a c) * L.graph.adj c d =
      ∑ b, K.graph.adj a b * Fintype.card (α.Edge b d) := by
  have key := Matrix.square_of_invertible _ _ (α.isBiunitary.block_mul_conjTranspose a d)
    (α.isBiunitary.conjTranspose_mul_block a d)
  simpa [Fintype.card_sigma] using key

include α in
/-- Two graphs with a biunitary connection have the same Perron–Frobenius eigenvalue. -/
theorem eigenvalue_eq [Nonempty V] : L.eigenvalue = K.eigenvalue := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : ∑ d, ((∑ c, Fintype.card (α.Edge v c) * L.graph.adj c d : ℕ) : ℝ) * L.weight d =
      L.eigenvalue * (α.dim * K.weight v) := by
    simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, L.sum_adj, mul_left_comm _ L.eigenvalue, α.sum_lower]
  have h2 : ∑ d, ((∑ b, K.graph.adj v b * Fintype.card (α.Edge b d) : ℕ) : ℝ) * L.weight d =
      K.eigenvalue * (α.dim * K.weight v) := by
    simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, α.sum_lower, mul_left_comm _ α.dim, K.sum_adj]
  simp only [α.card_paths_eq] at h1
  exact mul_right_cancel₀ (mul_pos α.dim_pos (K.weight_pos v)).ne' (h1.symm.trans h2)

/-- Every vertex of the upper graph has a vertical edge. -/
theorem exists_edge (v : V) : ∃ w, Nonempty (α.Edge v w) := by
  by_contra! h
  have h1 := α.sum_lower v
  simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at h1
  exact (mul_pos α.dim_pos (K.weight_pos v)).ne h1

/-- The end of a vertical edge weighs at most the eigenvalue times the weight of its start. -/
theorem weight_le {v : V} {w : W} (e : α.Edge v w) : L.weight w ≤ α.dim * K.weight v := by
  have h : (1 : ℝ) ≤ Fintype.card (α.Edge v w) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨e⟩)
  calc L.weight w ≤ Fintype.card (α.Edge v w) * L.weight w :=
        le_mul_of_one_le_left (L.weight_pos w).le h
    _ ≤ _ := Finset.single_le_sum (f := fun w => Fintype.card (α.Edge v w) * L.weight w)
        (fun w _ => mul_nonneg (Nat.cast_nonneg _) (L.weight_pos w).le) (Finset.mem_univ w)
    _ = _ := α.sum_lower v

include α in
/-- The Perron–Frobenius eigenvalue of the vertical edges is at least one. -/
theorem one_le_dim [Nonempty V] : 1 ≤ α.dim := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨w, ⟨e⟩⟩ := α.exists_edge v
  have h1 := α.weight_le e
  have h2 : K.weight v ≤ α.dim * L.weight w := α.conjugate.weight_le e
  have hv := K.weight_pos v
  have hw := L.weight_pos w
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h hv, mul_lt_mul_of_pos_right h hw]

end BiunitaryConnection

end Published2.Paragroup
