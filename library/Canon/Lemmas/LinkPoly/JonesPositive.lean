/-
The Jones polynomial of a positive knot diagram has no negative powers.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.StateCount
import Canon.Lemmas.Diagram.CircleCard

/-!
# The Jones polynomial of a positive knot diagram

The Jones polynomial of an oriented diagram with `n` crossings, all of them positive, is
`(-1) ^ n * ∑ x ^ (n + b) * (-x - x⁻¹) ^ (c - 1)` in `x = t ^ (1 / 2)`, the sum running over the
states with `b` crossings `B`-smoothed and `c` circles.  Switching one crossing of a state changes
its number of circles by at most one, and for a diagram of a knot the state without `B`-smoothed
crossings has at most `n + 1` circles, by the dual state lemma.  Hence `c - 1 ≤ n + b` for every
state, every term of the sum is a polynomial in `x`, and so is the Jones polynomial: a positive
knot diagram has a Jones polynomial without negative powers of `t`.

The hypothesis on the crossings is written out, so that the tests of the notions of positivity
can use these lemmas.

## Main results

* `LinkPoly.numCircles_le_of_numComponents_eq_one`: a state of a knot diagram with `n` crossings,
  `b` of them `B`-smoothed, has at most `n + 1 + b` circles.
* `LinkPoly.exists_jones_eq_toLaurent`: the Jones polynomial of a knot diagram all of whose
  crossings are positive is a polynomial in `t ^ (1 / 2)`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- In a code of a knot diagram with `n` crossings, a state with `b` crossings `B`-smoothed has at
most `n + 1 + b` circles. -/
theorem numCircles_le_of_numComponents_eq_one {D : PD} (h : D.numComponentsB = 1) (s : D.State) :
    D.numCircles s ≤ D.numCrossings + 1 + (Finset.univ.filter fun c => s c = true).card := by
  have hL := (PD.lipschitz_numCircles D).of_subset (Finset.empty_subset (stateEquiv D s))
  have hs : stateOf D (stateEquiv D s) = s := (stateEquiv D).left_inv s
  rw [hs, stateOf_empty] at hL
  have hd := (PD.isConnected_of_numComponents_eq_one D h).numCircles_add_numCircles_le
  have h1 := PD.one_le_numCircles D (by omega) (fun _ => true)
  have hcard : (stateEquiv D s).card = (Finset.univ.filter fun c => s c = true).card := rfl
  have := hL.1
  simp only [Finset.card_empty] at this
  omega

/-- For a unit `x` of a commutative ring and `k ≤ N`, the product `x ^ N * (-x - x⁻¹) ^ k` is
`x ^ (N - k) * (-x ^ 2 - 1) ^ k`. -/
theorem pow_mul_loop_pow {R : Type*} [CommRing R] (x : Rˣ) {N k : ℕ} (h : k ≤ N) :
    (x : R) ^ N * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ k =
      (x : R) ^ (N - k) * (-(x : R) ^ 2 - 1) ^ k := by
  have h1 : (x : R) * (-(x : R) - ((x⁻¹ : Rˣ) : R)) = -(x : R) ^ 2 - 1 := by
    rw [mul_sub, mul_neg, Units.mul_inv, sq]
  rw [← h1, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

/-- **The Jones polynomial of a positive knot diagram is a polynomial.**  If all crossings of an
oriented code with one component are positive, its Jones polynomial has no negative power of
`t ^ (1 / 2)`: a state with `b` crossings `B`-smoothed and `c` circles contributes
`t ^ ((n + b) / 2) * (-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (c - 1)`, and `c - 1 ≤ n + b`. -/
theorem exists_jones_eq_toLaurent {D : PD} (o : D.Orientation) (h : D.numComponentsB = 1)
    (hpos : ∀ c, D.sign o c = 1) : ∃ q : Polynomial ℤ, jones D o = Polynomial.toLaurent q := by
  have hp : (Finset.univ.filter fun c => D.sign o c = 1) = Finset.univ :=
    Finset.filter_true_of_mem fun c _ => hpos c
  have hm : (Finset.univ.filter fun c => D.sign o c = -1) = ∅ :=
    Finset.filter_false_of_mem fun c _ => by rw [hpos c]; norm_num
  refine ⟨(-1) ^ D.numCrossings * ∑ s : D.State,
    Polynomial.X ^ (D.numCrossings + (Finset.univ.filter fun c => s c = true).card -
        (D.numCircles s - 1)) * (-Polynomial.X ^ 2 - 1) ^ (D.numCircles s - 1), ?_⟩
  have hX : Polynomial.toLaurent (Polynomial.X : Polynomial ℤ) =
      (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := Polynomial.toLaurent_X
  rw [jones, jonesAt, hp, hm, Finset.card_empty, mul_zero, pow_zero, mul_one, Finset.card_univ,
    Fintype.card_fin, map_mul, map_pow, map_neg, map_one, map_sum, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hk : D.numCircles s - 1 ≤
      D.numCrossings + (Finset.univ.filter fun c => s c = true).card := by
    have := numCircles_le_of_numComponents_eq_one h s
    omega
  rw [map_mul, map_pow, map_pow, map_sub, map_neg, map_pow, map_one, hX, ← mul_assoc, ← pow_add,
    pow_mul_loop_pow _ hk]

end LinkPoly
