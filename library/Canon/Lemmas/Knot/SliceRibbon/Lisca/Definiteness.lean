/-
Linear chains with weights at least two are positive definite.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Chain
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chains with weights at least two are positive definite

## Main results

* `Knot.SliceRibbon.Lisca.chainGram_isSymm`: the Gram matrix of a chain is symmetric.
* `Knot.SliceRibbon.Lisca.chainGram_pos`: with weights at least two it is positive definite.
-/

open Matrix

namespace Knot.SliceRibbon.Lisca

/-- The Gram matrix of a chain is symmetric. -/
theorem chainGram_isSymm (a : List ℤ) : (chainGram a).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; rfl
  · simp [chainGram, h, Ne.symm h, or_comm]

/-- The value of a chain form bounds the square of the first coordinate and vanishes only at
zero. -/
theorem chainGram_bound {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) (w : Fin a.length → ℤ) :
    (∀ h : 0 < a.length, w ⟨0, h⟩ ^ 2 ≤ w ⬝ᵥ chainGram a *ᵥ w) ∧
      0 ≤ w ⬝ᵥ chainGram a *ᵥ w ∧ (w ⬝ᵥ chainGram a *ᵥ w = 0 → w = 0) := by
  induction a with
  | nil => exact ⟨fun h => absurd h (by simp), by simp, fun _ => funext fun i => i.elim0⟩
  | cons b l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (Fin.tail w)
    have hb := ha b List.mem_cons_self
    set y : ℤ := if h : 0 < l.length then Fin.tail w ⟨0, h⟩ else 0 with hy
    have hrow : ∑ j : Fin l.length, chainGram (b :: l) 0 j.succ * w j.succ = -y := by
      by_cases hl : 0 < l.length
      · rw [hy, dif_pos hl, Finset.sum_eq_single ⟨0, hl⟩ (fun j _ hj => ?_) (by simp)]
        · simp [chainGram, Fin.tail, Fin.ext_iff]
        · have : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
          simp [chainGram, Fin.ext_iff, this]
      · rw [hy, dif_neg hl, neg_zero]
        exact Finset.sum_eq_zero fun j _ => absurd j.pos hl
    have hsub : ∀ i j : Fin l.length, chainGram (b :: l) i.succ j.succ = chainGram l i j :=
      fun i j => by simp [chainGram]
    have hsym : ∀ j : Fin l.length, chainGram (b :: l) j.succ 0 = chainGram (b :: l) 0 j.succ :=
      fun j => (chainGram_isSymm (b :: l)).apply 0 j.succ
    have key : w ⬝ᵥ chainGram (b :: l) *ᵥ w =
        b * w 0 ^ 2 - 2 * w 0 * y + Fin.tail w ⬝ᵥ chainGram l *ᵥ Fin.tail w := by
      simp only [dotProduct, mulVec, List.length_cons, Fin.sum_univ_succ, hsub, hsym, mul_add,
        Finset.sum_add_distrib, Fin.tail]
      rw [show chainGram (b :: l) 0 0 = b from rfl, hrow, ← neg_neg y, ← hrow]
      simp only [neg_neg, mul_neg]
      rw [show ∑ x : Fin l.length, w x.succ * (chainGram (b :: l) 0 x.succ * w 0) =
          w 0 * ∑ x : Fin l.length, chainGram (b :: l) 0 x.succ * w x.succ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring]
      ring
    have hq : y ^ 2 ≤ Fin.tail w ⬝ᵥ chainGram l *ᵥ Fin.tail w := by
      rw [hy]; split_ifs with hl
      · exact h1 hl
      · simpa using h2
    have hw := sq_nonneg (w 0 - y)
    have hw' : 0 ≤ (b - 2) * w 0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    refine ⟨fun h => ?_, by nlinarith, fun h0 => ?_⟩
    · show w 0 ^ 2 ≤ _
      nlinarith
    · rw [key] at h0
      have hw0 : w 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by nlinarith [sq_nonneg (w 0)])
      rw [hw0] at h0
      have ht := h3 (by linarith [show b * (0 : ℤ) ^ 2 - 2 * 0 * y = 0 by ring])
      exact funext fun i => Fin.cases hw0 (fun j => congrFun ht j) i

/-- A chain with weights at least two is positive definite. -/
theorem chainGram_pos {a : List ℤ} (ha : ∀ x ∈ a, 2 ≤ x) {w : Fin a.length → ℤ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ chainGram a *ᵥ w :=
  lt_of_le_of_ne (chainGram_bound ha w).2.1 fun h => hw ((chainGram_bound ha w).2.2 h.symm)

end Knot.SliceRibbon.Lisca
