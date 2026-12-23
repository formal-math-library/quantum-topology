/-
The entries of the root vectors of the classical Lie algebras, and two orders of the basis.
-/
import Canon.Published3.Lie.RootVectorMatrix

/-!
# Entries of root vectors

In the order of `Published3.rootVectorMatrix` the basis vectors of the weights `e i`, `-e i` and `0`
have the places `i`, `n + i` and `2 n`.  The quantum groups number them by their weights, from the
highest weight `e 0` down to `-e 0`, so that opposite places are exchanged by `Fin.rev`.

## Main results

* `Published3.rootVectorMatrix_apply`: the entries of a root vector.
* `Published3.placeByWeight S n x`: the place of the `x`-th basis vector by weight.
* `Published3.coe_placeByWeight_rev`: it takes opposite places to opposite places.
-/

namespace Published3

variable {R : Type*} [Ring R]

/-- The entries of a root vector: `1` at the places `a` and `b`, and the opposite of a coefficient
at the opposite places. -/
theorem rootVectorMatrix_apply (S : ClassicalSeries) (n : ℕ) (a b x y : Fin (S.dim n)) :
    rootVectorMatrix R S n a b x y = (if (x : ℕ) = a ∧ (y : ℕ) = b then 1 else 0) -
      (if S = .A ∨ S = .C ∧ (b : ℕ) = oppositePlace n a then 0 else
        if S = .C ∧ ¬ ((a : ℕ) < n ↔ (b : ℕ) < n) then -1 else 1) *
      if (x : ℕ) = oppositePlace n b ∧ (y : ℕ) = oppositePlace n a then 1 else 0 := by
  have h : (Matrix.single a b 1 : Matrix _ _ R) x y =
      if (x : ℕ) = a ∧ (y : ℕ) = b then 1 else 0 := by
    simp only [Matrix.single_apply, Fin.ext_iff, eq_comm]
  rw [rootVectorMatrix]
  by_cases h1 : S = .A ∨ S = .C ∧ (b : ℕ) = oppositePlace n a
  · rw [if_pos h1, if_pos h1, h, zero_mul, sub_zero]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : S = .C ∧ ¬ ((a : ℕ) < n ↔ (b : ℕ) < n)
    · rw [if_pos h2, if_pos h2, neg_one_mul, sub_neg_eq_add, Matrix.add_apply, h, Matrix.of_apply]
    · rw [if_neg h2, if_neg h2, one_mul, Matrix.sub_apply, h, Matrix.of_apply]

/-- The dimension of the vector representation, in the series with a form. -/
theorem _root_.ClassicalSeries.dim_eq_two_mul_or {S : ClassicalSeries} (hS : S ≠ .A) (n : ℕ) :
    S.dim n = 2 * n ∨ S.dim n = 2 * n + 1 := by
  rcases S with _ | ⟨_ | _⟩ | _
  exacts [absurd rfl hS, .inl rfl, .inr rfl, .inl rfl]

/-- The place of the `x`-th vector of the basis that is ordered by the weights, from the highest one
down: `x` for `x < n`, `n + i` for the `i`-th vector from the end, and the last place for the middle
vector of `so (2 n + 1)`. -/
def placeByWeight (S : ClassicalSeries) (n : ℕ) (x : Fin (S.dim n)) : Fin (S.dim n) :=
  ⟨if (x : ℕ) < n then x else if S.dim n - 1 - x < n then n + (S.dim n - 1 - x) else 2 * n, by
    have h := x.isLt
    by_cases hS : S = .A
    · subst hS
      exact (if_pos h).trans_lt h
    · have := ClassicalSeries.dim_eq_two_mul_or hS n
      split_ifs <;> omega⟩

/-- In the series with a form, vectors of opposite weights have opposite places. -/
theorem coe_placeByWeight_rev {S : ClassicalSeries} (hS : S ≠ .A) {n : ℕ} (x : Fin (S.dim n)) :
    (placeByWeight S n x.rev : ℕ) = oppositePlace n (placeByWeight S n x) := by
  have h := x.isLt
  have := ClassicalSeries.dim_eq_two_mul_or hS n
  simp only [placeByWeight, oppositePlace, Fin.val_rev]
  split_ifs <;> omega

/-- In the series with a form, different vectors have different places. -/
theorem placeByWeight_injective {S : ClassicalSeries} (hS : S ≠ .A) (n : ℕ) :
    Function.Injective (placeByWeight S n) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have := ClassicalSeries.dim_eq_two_mul_or hS n
  rw [Fin.ext_iff] at h ⊢
  simp only [placeByWeight] at h
  split_ifs at h <;> omega

end Published3
