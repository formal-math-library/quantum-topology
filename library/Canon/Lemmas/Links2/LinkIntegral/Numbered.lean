/-
Uni-trivalent graphs with numbered vertices and with legs numbered circle by circle.
-/
import Canon.Jacobi.KnotIntegral
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sum.Order

/-!
# Numbered uni-trivalent graphs

A uni-trivalent graph with legs on circles is numbered when its trivalent vertices are `Fin t`, the
half-edges at each of them `Fin 3`, and the `c i` legs on the circle `i` are `(i, 0), (i, 1), …` in
their order along the circle.

## Main definitions

* `Published2.LinkIntegral.numberings`: the number of numberings of a graph.
* `Published2.LinkIntegral.firstHalves`: a direction for every edge of a numbered graph.
-/

open Jacobi Jacobi.Diagram

namespace Published2.LinkIntegral

variable {S : Type} [Fintype S]

/-- The number of ways to number a diagram with `t` trivalent vertices and `c i` legs on the circle
`i`: the trivalent vertices and the half-edges at each of them are numbered in any order, and the
legs on a circle in their cyclic order, starting from any of them. -/
def numberings (t : ℕ) (c : S → ℕ) : ℕ :=
  t.factorial * 6 ^ t * ∏ i, max 1 (c i)

/-- The numberings are those of the trivalent vertices, of the half-edges at each of them, and the
choices of a first leg on the circles that have legs. -/
theorem numberings_eq_card [DecidableEq S] (t : ℕ) (c : S → ℕ) :
    numberings t c = Fintype.card (Equiv.Perm (Fin t) × (Fin t → Equiv.Perm (Fin 3)) ×
      ((i : {i : S // c i ≠ 0}) → Fin (c i))) := by
  have h : ∏ i, max 1 (c i) = ∏ i : {i : S // c i ≠ 0}, c i := by
    rw [← Fintype.prod_subtype_mul_prod_subtype fun i => c i ≠ 0,
      Finset.prod_eq_one (s := (Finset.univ : Finset {i : S // ¬c i ≠ 0})), mul_one]
    · exact Finset.prod_congr rfl fun i _ => max_eq_right (Nat.one_le_iff_ne_zero.2 i.2)
    · exact fun i _ => by rw [not_not.1 i.2]; rfl
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_pi, numberings, mul_assoc, h]
  simp only [Fintype.card_fin]
  rfl

variable [LinearOrder S]

/-- A direction for every edge of a numbered graph, given by the tails: of the two halves of an
edge the first one in the lexicographic order, in which the trivalent vertices come before the
legs. -/
def firstHalves {t : ℕ} {c : S → ℕ} (G : Diagram (Fin t) (Σ i, Fin (c i))) :
    Finset (HalfEdge (Fin t) (Σ i, Fin (c i))) :=
  Finset.univ.filter fun h => (toLex (h.map toLex toLex) : (Fin t ×ₗ Fin 3) ⊕ₗ Σₗ i, Fin (c i)) <
    toLex ((G.pair h).map toLex toLex)

/-- The first halves of the edges contain one half of every edge. -/
theorem isEdgeDirection_firstHalves {t : ℕ} {c : S → ℕ} (G : Diagram (Fin t) (Σ i, Fin (c i))) :
    G.IsEdgeDirection (firstHalves G) := by
  intro h
  have hne : (toLex ((G.pair h).map toLex toLex) : (Fin t ×ₗ Fin 3) ⊕ₗ Σₗ i, Fin (c i)) ≠
      toLex (h.map toLex toLex) := fun e =>
    G.pair_ne h ((toLex.injective.sumMap toLex.injective) (toLex.injective e))
  simp only [firstHalves, Finset.mem_filter, Finset.mem_univ, true_and, G.pair_pair, not_lt]
  exact ⟨le_of_lt, fun l => lt_of_le_of_ne l hne.symm⟩

end Published2.LinkIntegral
