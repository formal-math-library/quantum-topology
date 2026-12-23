/-
Evaluation of the partial trace of the operator of a braid word for the colour 2.
-/
import Canon.Lemmas.LinkPoly.JonesBraidEval

/-!
# The partial trace of a braid word for the colour 2

A braid word on `r + n` strands acts on the `(r + n)`-th tensor power of the two-dimensional
representation of quantum `sl₂`.  If the last `n` strands are closed up, an operator on the `r`-th
tensor power is left.  This file computes its entries on lists of integers, in the way in which
`Canon.Lemmas.LinkPoly.JonesBraidEval` computes the broken trace.

## Main definitions

* `JonesUnknot.partialTrace n w x y`: the list of coefficients of an entry of the operator.

## Main results

* `JonesUnknot.sum_braidMatrix_two_append`: the entry in terms of the computed list.
-/

open LaurentPolynomial

namespace JonesUnknot

open Braid.JonesEval ColoredJones

/-- The entries of the operator of a word on the tensor power of the two-dimensional
representation, computed on trees: the entry in row `a` and column `b` is read off at `b` from the
tree that the word makes of the basis vector `a`. -/
theorem braidMatrix_two_apply {m : ℕ} (w : List (Fin (m - 1) × Bool)) (a b : Fin m → Fin 2) :
    braidMatrix 2 m w a b =
      T (-weight (letters w)) *
        interp (T 2) ((run (letters w) (PT.basisAt (pf a) 0 m)).getAt (pf b) 0) := by
  have h : ∀ b, (Pi.single a 1 : (Fin m → Fin 2) → ℤ[T;T⁻¹]) b =
      T 0 * interp (T 2) ((PT.basisAt (pf a) 0 m).getAt (pf b) 0) := by
    intro b
    rw [PT.getAt_basisAt, T_zero, one_mul, Pi.single_apply]
    have hiff : (∀ j, 0 ≤ j → j < 0 + m → pf b j = pf a j) ↔ b = a := by
      refine ⟨fun hall => funext fun j => fin_two_eq_of_decide _ _ ?_, fun h _ _ _ => h ▸ rfl⟩
      simpa [pf] using hall j.val (Nat.zero_le _) (by simp)
    by_cases hb : b = a
    · rw [if_pos hb, if_pos (hiff.2 hb)]
      simp
    · rw [if_neg hb, if_neg (mt hiff.1 hb), interp_nil]
  have key := vecMul_braidMatrix_two w 0 _ _ h b
  rw [Matrix.single_one_vecMul, zero_sub] at key
  exact key

/-- The partial trace of a word over its last `n` strands, at the basis vectors `x` and `y` of the
other strands, given by the lists of their tensor factors: the list of coefficients of a polynomial
in `y = T²`, up to a power of `T`. -/
def partialTrace (n : ℕ) (w : List (ℕ × Bool)) (x y : List Bool) : List ℤ :=
  ((paths n).map fun l => pshift (2 * ones (fl l) n)
    ((run w (PT.basisAt (fl (x ++ l)) 0 (x.length + n))).getAt (fl (y ++ l)) 0)).foldr padd []

/-- Every basis vector comes from the list of its tensor factors. -/
theorem exists_mem_paths {n : ℕ} (a : Fin n → Fin 2) : ∃ l ∈ paths n, stateOf n l = a := by
  induction n with
  | zero => exact ⟨[], by simp [paths], Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨l, hl, h⟩ := ih (Fin.tail a)
    refine ⟨decide (a 0 = 1) :: l, ?_, ?_⟩
    · rcases Bool.eq_false_or_eq_true (decide (a 0 = 1)) with h0 | h0 <;> simp [paths, h0, hl]
    · rw [stateOf_cons, h]
      conv_rhs => rw [← Fin.cons_self_tail a]
      congr 1
      generalize a 0 = x
      fin_cases x <;> rfl

/-- The lists of the tensor factors of two basis vectors put side by side. -/
theorem append_stateOf {r n : ℕ} {x : List Bool} (hx : x.length = r) (l : List Bool) :
    Fin.append (stateOf r x) (stateOf n l) = stateOf (r + n) (x ++ l) := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    have hi : i.val < x.length := by rw [hx]; exact i.isLt
    simp [stateOf, List.getElem?_append_left hi]
  | right i =>
    have hi : x.length ≤ x.length + i.val := by omega
    simp [stateOf, ← hx, List.getElem?_append_right hi]

/-- The partial trace of the operator of a word over its last `n` strands, computed on lists of
integers. -/
theorem sum_braidMatrix_two_append {r n : ℕ} (w : List (Fin (r + n - 1) × Bool)) {x y : List Bool}
    (hx : x.length = r) (hy : y.length = r) :
    ∑ t : Fin n → Fin 2,
      braidMatrix 2 (r + n) w (Fin.append (stateOf r x) t) (Fin.append (stateOf r y) t) *
        T (-(2 * ((((2 : ℕ) : ℤ) - 1) * n - 2 * ∑ j, ((t j : ℕ) : ℤ)))) =
      T (-weight (letters w) - 2 * n) *
        interp (T 2) (partialTrace n (letters w) x y) := by
  have hterm : ∀ l ∈ paths n,
      braidMatrix 2 (r + n) w (Fin.append (stateOf r x) (stateOf n l))
          (Fin.append (stateOf r y) (stateOf n l)) *
        T (-(2 * ((((2 : ℕ) : ℤ) - 1) * n - 2 * ∑ j, (((stateOf n l j : Fin 2) : ℕ) : ℤ)))) =
      T (-weight (letters w) - 2 * n) *
        interp (T 2) (pshift (2 * ones (fl l) n)
          ((run (letters w) (PT.basisAt (fl (x ++ l)) 0 (x.length + n))).getAt
            (fl (y ++ l)) 0)) := by
    intro l hl
    have hl' := length_of_mem_paths hl
    rw [append_stateOf hx, append_stateOf hy, braidMatrix_two_apply, sum_val_eq_ones,
      pf_stateOf (by simp [hy, hl']), pf_stateOf (by simp [hx, hl']), pf_stateOf hl'.le,
      interp_pshift, T_pow, hx, mul_right_comm, ← T_add, ← mul_assoc, ← T_add]
    congr 2
    push_cast
    ring
  rw [sum_eq_sum_paths, List.map_congr_left hterm, List.sum_map_mul_left, partialTrace,
    interp_foldr_padd, List.map_map]
  rfl

/-- A list of zeros has the value zero. -/
theorem interp_eq_zero {R : Type*} [CommRing R] (y : R) {p : List ℤ} (h : ∀ a ∈ p, a = 0) :
    interp y p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [interp_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]
    simp

end JonesUnknot
