/-
The sum over the ladders at a crossing of two strands that carry sets of letters.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Basic

/-!
# The ladder sum of a crossing

At a crossing of two strands the calculus of Murakami, Ohtsuki and Yamada puts a sum of ladders.
With both strands pointing up, let the sets `A` and `B` of letters come in at the lower left and at
the lower right, and let `C` and `E` leave at the upper left and at the upper right.  A ladder whose
lower rung carries the set `S` has `A ∪ S` on its left upright, `B \ S` on its right upright and
`(A ∪ S) \ C` on its upper rung.

## Main definitions

* `GlFoam.letterWeight`: the sum of the weights of the letters of a set.
* `GlFoam.ladderExponent`: the power of the variable for the four vertices of a ladder.
* `GlFoam.ladderSum`: the sum over the ladders.
-/

namespace GlFoam

open Finset QuantumGroup.ExteriorWebs

variable {N : ℕ}

/-- The signed number of pairs of letters, one in each of two sets. -/
def crossDiff (X Y : Finset (Fin N)) : ℤ := cross X Y - cross Y X

/-- The sum of the weights `N - 1, N - 3, …, 1 - N` of the letters of a set. -/
def letterWeight (X : Finset (Fin N)) : ℤ := ∑ i ∈ X, ((N : ℤ) - 1 - 2 * (i : ℕ))

/-- The weight of a set of letters is the signed number of pairs that separate it from the rest. -/
theorem crossDiff_compl (X : Finset (Fin N)) : crossDiff X Xᶜ = letterWeight X := by
  have h1 : (cross X univ : ℤ) - cross univ X = letterWeight X := by
    induction X using Finset.induction_on with
    | empty => simp [letterWeight]
    | insert i X hi ih =>
      have h2 : (univ.filter fun j => i < j) = Ioi i := by ext; simp
      have h3 : (univ.filter fun j => j < i) = Iio i := by ext; simp
      have h4 := i.isLt
      rw [letterWeight, sum_insert hi, ← letterWeight, ← ih, cross_insert_left hi,
        cross_insert_right _ hi, cross_singleton_left, cross_singleton_right, h2, h3, Fin.card_Ioi,
        Fin.card_Iio]
      push_cast [Nat.sub_sub]
      omega
  rw [← h1, ← union_compl X, cross_union_right _ disjoint_compl_right,
    cross_union_left disjoint_compl_right, crossDiff]
  push_cast
  ring

/-- Half of the sum over the four vertices of a ladder of the signed number of pairs of letters, one
on the thin edge to the left and one on the thin edge to the right. -/
def ladderExponent (A B C S : Finset (Fin N)) : ℤ :=
  cross A S + cross S (B \ S) + cross C ((A ∪ S) \ C) + cross ((A ∪ S) \ C) (B \ S) -
    A.card * B.card + (B \ S).card ^ 2

/-- The sum over the ladders at a crossing in the variable `v⁻¹`, for the sign `ε` of the
crossing. -/
noncomputable def ladderSum {K : Type*} [Field K] (v : Kˣ) (ε : ℤ) (A B C E : Finset (Fin N)) : K :=
  ∑ S ∈ (B \ A).powerset with C ⊆ A ∪ S ∧ Disjoint ((A ∪ S) \ C) (B \ S) ∧
      ((A ∪ S) \ C) ∪ (B \ S) = E,
    (-1) ^ (S.card - (B.card - A.card)) *
      ((v ^ (-ε * ((if A.card = B.card then (A.card : ℤ) * (N - A.card) else
        -(min A.card B.card : ℕ)) + (S.card - (B.card - A.card) : ℕ)) +
          ladderExponent A B C S) : Kˣ) : K)

end GlFoam
