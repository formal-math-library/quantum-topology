/-
The critical points on the neck of genus two which are joined by solutions with one insertion.
-/
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Order.Units

/-!
# The next critical point

The critical points on the neck of genus two are given by three signs.  The index of a solution
determines the critical point at its end by that at its start.

## Main definition

* `FurtherProofs.PropertyP.nextSigns`: the signs of the next critical point.

## Main result

* `FurtherProofs.PropertyP.eq_nextSigns`
-/

namespace FurtherProofs.PropertyP

/-- The signs of the critical point to which solutions with one insertion run from the critical
point with the signs `s`, if the term has the sign `σ` at the start and the sign `σ'` at the end. -/
def nextSigns (σ σ' : ℤˣ) (s : Fin 3 → ℤˣ) : Fin 3 → ℤˣ :=
  ![-(σ * σ' * s 0), -(σ * σ' * s 0), -(σ * s 0 * s 2)]

/-- **The next critical point** is determined by the index. -/
theorem eq_nextSigns {p q : Fin 3 → ℤˣ} {σ σ' : ℤˣ} {i j m : ℤ} (hi : Odd i ↔ p 2 = -1)
    (hj : Odd j ↔ q 2 = -1)
    (h : 2 * (2 * j - 2 * i + 4 * m) + (Finset.card {k : Fin 2 | q (![1, 0] k) = σ'} -
      Finset.card {k : Fin 2 | p (![1, 0] k) = σ} : ℤ) = 2) :
    p 1 = p 0 ∧ q = nextSigns σ σ' p := by
  have key : ∀ (p q : Fin 3 → ℤˣ) (σ σ' : ℤˣ), (q 2 = p 2 ∧
      Finset.card {k : Fin 2 | q (![1, 0] k) = σ'} = 2 ∧
        Finset.card {k : Fin 2 | p (![1, 0] k) = σ} = 0) ∨ (q 2 = -p 2 ∧
      Finset.card {k : Fin 2 | q (![1, 0] k) = σ'} = 0 ∧
        Finset.card {k : Fin 2 | p (![1, 0] k) = σ} = 2) → p 1 = p 0 ∧ q = nextSigns σ σ' p := by
    decide
  have h1 : Finset.card {k : Fin 2 | q (![1, 0] k) = σ'} ≤ 2 := Finset.card_le_univ _
  have h2 : Finset.card {k : Fin 2 | p (![1, 0] k) = σ} ≤ 2 := Finset.card_le_univ _
  refine key p q σ σ' ?_
  rw [Int.odd_iff] at hi hj
  rcases Int.units_eq_one_or (p 2) with h3 | h3 <;>
    rcases Int.units_eq_one_or (q 2) with h4 | h4 <;>
    simp only [h3, h4, neg_neg, true_and, false_and, or_false, false_or, iff_true,
      show ((1 : ℤˣ) = -1) = False by decide, show ((-1 : ℤˣ) = 1) = False by decide,
      iff_false] at hi hj ⊢ <;> omega

end FurtherProofs.PropertyP
