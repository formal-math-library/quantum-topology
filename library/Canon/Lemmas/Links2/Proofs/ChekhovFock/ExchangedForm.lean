/-
The skew adjacency matrix after a diagonal exchange and the official matrix mutation.
-/
import Canon.Cluster.ExchangeMatrix
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.FlipRelations

/-!
# The exchanged form and matrix mutation

The relations between diagonal exchanges are proved for gluings whose skew adjacency matrices are
related by `Canon.TriangleGluing.ExchangedForm`. When the edge `i` is the diagonal of a square with
sides `j, k, l, m`, this relation says that the second matrix is the official mutation
`Cluster.matrixMutation` of the first at `i`, provided that no two neighbouring sides of the square
are the same edge. If two neighbouring sides are the same edge, so that one of the faces is folded
onto itself before or after the exchange, the second matrix is the mutation only when the row of `i`
is zero.

## Main statements

* `Published2.Links.ChekhovFock.exchangedForm_iff_eq_matrixMutation`
* `Published2.Links.ChekhovFock.eq_matrixMutation_iff_of_exchangedForm`
-/

open Canon Canon.TriangleGluing

namespace Published2.Links.ChekhovFock

variable {E F F' : Type*} [DecidableEq E]

/-- The mutation of a skew-symmetric matrix at `i` adds multiples of the row and the column of `i`:
the multiple is the positive part of the entry in the row of `i`, and `-2` at `i` itself. -/
private theorem matrixMutation_apply_of_skew {B : Matrix E E ℤ} (hB : B.transpose = -B)
    (i h g : E) :
    Cluster.matrixMutation id B i h g = B h g + (if i = h then -2 else max (B i h) 0) * B i g -
      (if i = g then -2 else max (B i g) 0) * B i h := by
  have hs : ∀ a b, B b a = -B a b := fun a b => congrFun (congrFun hB a) b
  have hi : B i i = 0 := by have := hs i i; omega
  simp only [Cluster.matrixMutation, Matrix.of_apply, id_eq]
  by_cases h₁ : i = h
  · subst h₁
    simp only [true_or, if_true, hi]
    ring
  by_cases h₂ : i = g
  · subst h₂
    simp only [or_true, if_true, hi, hs i h]
    ring
  rw [if_neg (by rintro (e | e) <;> [exact h₁ e.symm; exact h₂ e.symm]), if_neg h₁, if_neg h₂,
    hs i h, abs_neg]
  have e : ∀ x : ℤ, |x| = 2 * max x 0 - x := fun x => by
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_right hx]; ring
    · rw [abs_of_nonneg hx, max_eq_left hx]; ring
  rw [e, e, show (2 * max (B i h) 0 - B i h) * B i g + -B i h * (2 * max (B i g) 0 - B i g) =
    2 * (max (B i h) 0 * B i g - max (B i g) 0 * B i h) by ring,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  ring

variable [Fintype F] {G : TriangleGluing E F} {G' : TriangleGluing E F'} {i j k l m : E}

/-- If no two neighbouring sides of a square are the same edge, the shift of an edge is the positive
part of its entry in the row of the diagonal. -/
private theorem exchangeShift_eq (hsq : G.IsSquare i j k l m)
    (hne : j ≠ k ∧ k ≠ l ∧ l ≠ m ∧ m ≠ j) (g : E) :
    exchangeShift i k m g = if i = g then -2 else max (G.skewAdjacency i g) 0 := by
  obtain ⟨-, hk, -, hm⟩ := side_ne_of_square hsq
  rw [skewAdjacency_row_of_square hsq, exchangeShift]
  split_ifs <;> grind

/-- **The exchanged form of a square is the official matrix mutation**, if no two neighbouring sides
of the square are the same edge. -/
theorem exchangedForm_iff_eq_matrixMutation (hsq : G.IsSquare i j k l m)
    (hne : j ≠ k ∧ k ≠ l ∧ l ≠ m ∧ m ≠ j) :
    G.ExchangedForm G' i k m ↔
      G'.skewAdjacency = Cluster.matrixMutation id G.skewAdjacency i := by
  simp only [← Matrix.ext_iff, matrixMutation_apply_of_skew G.skewAdjacency_transpose,
    ← exchangeShift_eq hsq hne]
  rfl

/-- The exchanged form of a square is the official matrix mutation exactly if no two neighbouring
sides of the square are the same edge or the row of the diagonal is zero. -/
theorem eq_matrixMutation_iff_of_exchangedForm (hsq : G.IsSquare i j k l m)
    (h : G.ExchangedForm G' i k m) :
    G'.skewAdjacency = Cluster.matrixMutation id G.skewAdjacency i ↔
      (j ≠ k ∧ k ≠ l ∧ l ≠ m ∧ m ≠ j) ∨ ∀ g, G.skewAdjacency i g = 0 := by
  refine ⟨fun e => or_iff_not_imp_left.2 fun hne g => ?_, ?_⟩
  · -- a side that is both gained and lost has the shift `1` and the entry `0`
    obtain ⟨a, hs, ha, hai⟩ : ∃ a, exchangeShift i k m a = 1 ∧ G.skewAdjacency i a = 0 ∧ i ≠ a := by
      obtain ⟨-, hk, -, hm⟩ := side_ne_of_square hsq
      obtain ⟨h₁, h₂, h₃, h₄⟩ := not_three_sides_of_square hsq
      by_cases hjk : j = k ∨ k = l
      · refine ⟨k, ?_, ?_, hk.symm⟩
        · rw [exchangeShift]
          grind
        · rw [skewAdjacency_row_of_square hsq]
          grind
      · refine ⟨m, ?_, ?_, hm.symm⟩
        · rw [exchangeShift]
          grind
        · rw [skewAdjacency_row_of_square hsq]
          grind
    have h₁ := h a g
    have h₂ := congrFun (congrFun e a) g
    rw [matrixMutation_apply_of_skew G.skewAdjacency_transpose, if_neg hai, ha, max_self] at h₂
    simp only [Equiv.refl_symm, Equiv.refl_apply, hs, ha] at h₁
    linarith
  · rintro (hne | h0)
    · exact (exchangedForm_iff_eq_matrixMutation hsq hne).1 h
    · ext a b
      rw [matrixMutation_apply_of_skew G.skewAdjacency_transpose, h0, h0, mul_zero, mul_zero]
      refine (h a b).trans ?_
      rw [h0, h0, mul_zero, mul_zero]

end Published2.Links.ChekhovFock
