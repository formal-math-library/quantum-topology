/-
The sum of the Alexander functions of the components of a grid diagram, and the state sum.
-/
import Canon.Lemmas.Grid.AlexanderIntegral
import Canon.Lemmas.Grid.ComponentSign
import Canon.Lemmas.Grid.GradingCut
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Rat.Floor

/-!
# The total Alexander function and the state sum of a grid diagram

The Alexander functions of the components of a grid diagram take half-integral values, but their
sum over the components is an integer: the total Alexander function.  The state sum of the
diagram is the sum over the grid states `x` of `(-1) ^ M(x) t ^ A(x)`, where `M` is the Maslov
function and `A` the total Alexander function.

## Main definitions

* `Grid.Diagram.totalAlexander`: the sum of the Alexander functions of the components, as an
  integer.
* `Grid.Diagram.stateSum`: the state sum, a Laurent polynomial.

## Main statements

* `Grid.Diagram.sum_alexander`: the sum of the Alexander functions of the components in terms
  of the numbers of pairs of points: `I(x, X) - I(x, O) + (I(O, O) - I(X, X) - (n - l)) / 2`.
* `Grid.Diagram.even_pairCount_add_pairCount_add`: `I(X, X) + I(O, O)` has the parity of
  `n + l`.
* `Grid.Diagram.totalAlexander_cast`: the sum of the Alexander functions of the components is
  the total Alexander function.
-/

open Finset Equiv LaurentPolynomial

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The total Alexander function of a grid diagram on its grid states: the sum of the Alexander
functions of the components, which is an integer (`Grid.Diagram.totalAlexander_cast`). -/
noncomputable def totalAlexander (G : Diagram n) (x : Perm (Fin n)) : ℤ :=
  ⌊∑ c, G.alexander x c⌋

/-- The state sum of a grid diagram: the sum over the grid states `x` of `(-1) ^ M(x) t ^ A(x)`,
for the Maslov function `M` and the total Alexander function `A`. -/
noncomputable def stateSum (G : Diagram n) : ℤ[T;T⁻¹] :=
  ∑ x : Perm (Fin n), ((G.maslov x).negOnePow : ℤ) • T (G.totalAlexander x)

/-- The sum of the Alexander functions of the components at a grid state `x`, in terms of the
numbers of pairs of points: `I(x, X) - I(x, O) + (I(O, O) - I(X, X) - (n - l)) / 2`, where `l`
is the number of components. -/
theorem sum_alexander (G : Diagram n) (x : Perm (Fin n)) :
    ∑ c, G.alexander x c =
      (pairCount (statePointsB x) (markPoints G.X univ) : ℚ) -
        pairCount (statePointsB x) (markPoints G.O univ) +
        ((pairCount (markPoints G.O univ) (markPoints G.O univ) : ℚ) -
          pairCount (markPoints G.X univ) (markPoints G.X univ) -
          ((n : ℚ) - Fintype.card G.Component)) / 2 := by
  have h := G.maslov_sub_maslov_of_exchange ⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩ rfl x
  have h1 := pairCount_markPoints_univ_statePoints x G.O
  have h2 := pairCount_markPoints_univ_statePoints x G.X
  have h3 : G.maslov x - (⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩ : Diagram n).maslov x =
      2 * ((pairCount (statePointsB x) (markPoints G.X univ) : ℤ) -
        pairCount (statePointsB x) (markPoints G.O univ)) +
      pairCount (markPoints G.O univ) (markPoints G.O univ) -
      pairCount (markPoints G.X univ) (markPoints G.X univ) := by
    unfold maslov symPairCount
    linarith
  rw [h3] at h
  push_cast at h
  linarith

/-- The numbers of pairs of decorations of the same kind in increasing position, for the two
kinds, add up to a number with the parity of the grid number plus the number of components. -/
theorem even_pairCount_add_pairCount_add (G : Diagram n) :
    Even (pairCount (markPoints G.X univ) (markPoints G.X univ) +
      pairCount (markPoints G.O univ) (markPoints G.O univ) + (n + Fintype.card G.Component)) := by
  have h := sign_mul_sign_eq_neg_one_pow G.X G.O
  have hs : ((Perm.sign G.X : ℤˣ) : ℤ) * ((Perm.sign G.O : ℤˣ) : ℤ) =
      (-1) ^ (n + Fintype.card G.Component) := by
    rw [← G.sign_next, next, Perm.sign_mul, Perm.sign_inv, Units.val_mul]
  rw [hs] at h
  have h2 : (-1 : ℤ) ^ (pairCount (markPoints G.X univ) (markPoints G.X univ) +
      pairCount (markPoints G.O univ) (markPoints G.O univ) +
      (n + Fintype.card G.Component)) = 1 := by
    rw [pow_add, ← h, ← pow_add, ← two_mul, pow_mul]
    simp
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h2

/-- The sum of the Alexander functions of the components of a grid diagram is an integer, the
total Alexander function. -/
theorem totalAlexander_cast (G : Diagram n) (x : Perm (Fin n)) :
    ((G.totalAlexander x : ℤ) : ℚ) = ∑ c, G.alexander x c := by
  obtain ⟨q, hq⟩ := G.even_pairCount_add_pairCount_add
  have h : ∑ c, G.alexander x c =
      (((pairCount (statePointsB x) (markPoints G.X univ) : ℤ) -
        pairCount (statePointsB x) (markPoints G.O univ) +
        (pairCount (markPoints G.O univ) (markPoints G.O univ) + Fintype.card G.Component - q) :
          ℤ) : ℚ) := by
    rw [G.sum_alexander x]
    have hq' : ((pairCount (markPoints G.X univ) (markPoints G.X univ) : ℕ) : ℚ) +
        pairCount (markPoints G.O univ) (markPoints G.O univ) +
        ((n : ℚ) + Fintype.card G.Component) = q + q := by
      exact_mod_cast congrArg (fun m : ℕ => (m : ℚ)) hq
    push_cast
    linarith
  unfold totalAlexander
  rw [h, Int.floor_intCast]

end Diagram

end Grid
