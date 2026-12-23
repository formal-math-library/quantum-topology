import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.LinkPoly.JonesCubeRoot

/-!
# The unnormalised Jones polynomial as a signed state sum

The graded Euler characteristic of the Khovanov complex of an oriented diagram is a sum over
states.  This file brings the other side of that identity into the same form: for an oriented
diagram whose states all have at least one circle,

`(q + q⁻¹) * V(D) |_{t ^ (1 / 2) = -q}
    = ∑ s, (-1) ^ (m + b s) * q ^ (p - 2 * m + b s) * (q + q⁻¹) ^ (circles of s)`,

where `p` and `m` are the numbers of positive and negative crossings and `b s` is the number of
crossings that the state `s` smooths by the `B`-smoothing.

* `LinkPoly.eval₂_jones`: substituting a unit `y` for the variable of the Jones polynomial gives
  the Jones state sum at `y`.
* `LinkPoly.mul_eval₂_neg_jones`: the displayed identity.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- Substituting a unit `y` of a commutative ring for the variable of the Jones polynomial gives
the Jones state sum at `y`. -/
theorem eval₂_jones {R : Type*} [CommRing R] (f : ℤ →+* R) (y : Rˣ) (D : PD)
    (o : D.Orientation) :
    eval₂ f y (jones D o) = jonesAt y D o := by
  have h1 : eval₂ f y (((isUnit_T 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (y : R) := by
    rw [IsUnit.unit_spec, eval₂_T, zpow_one]
  have h2 : eval₂ f y ((((isUnit_T 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = ((y⁻¹ : Rˣ) : R) := by
    have : ((((isUnit_T 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
      rw [Units.inv_eq_of_mul_eq_one_right]
      rw [IsUnit.unit_spec, ← T_add]
      simp
    rw [this, eval₂_T, zpow_neg, zpow_one]
  unfold jones jonesAt
  simp only [map_mul, map_pow, map_sum, map_sub, map_neg, map_one, h1, h2]

/-- **The unnormalised Jones polynomial as a signed state sum.**  For an oriented diagram all of
whose states have at least one circle, `(q + q⁻¹)` times the Jones polynomial with `-q`
substituted for `t ^ (1 / 2)` is the sum over all states `s` of
`(-1) ^ (m + b s) * q ^ (p - 2 * m + b s) * (q + q⁻¹) ^ c s`: here `p`, `m` count the positive
and negative crossings, `b s` the crossings with the `B`-smoothing and `c s` the circles. -/
theorem mul_eval₂_neg_jones (D : PD) (o : D.Orientation) (hD : ∀ s : D.State, 1 ≤ D.numCircles s) :
    (T 1 + T (-1)) * eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (jones D o) =
      ∑ s : D.State,
        ((-1 : ℤ) ^ ((Finset.univ.filter fun c => D.sign o c = -1).card +
            (Finset.univ.filter fun c => s c = true).card)) •
          (T (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
              2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) +
              ((Finset.univ.filter fun c => s c = true).card : ℤ)) *
            (T 1 + T (-1)) ^ D.numCircles s) := by
  rw [eval₂_jones]
  unfold jonesAt
  set p := (Finset.univ.filter fun c => D.sign o c = 1).card with hp
  set m := (Finset.univ.filter fun c => D.sign o c = -1).card with hm
  have hn : D.numCrossings = p + m := (card_sign_add_card_sign D o).symm
  have hy : ((-(isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 1 := by
    rw [Units.val_neg, IsUnit.unit_spec]
  have hy' : (((-(isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hy, neg_mul_neg, ← T_add]
    simp
  rw [hy, hy', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  set b := (Finset.univ.filter fun c => s c = true).card with hb
  obtain ⟨k, hk⟩ : ∃ k, D.numCircles s = k + 1 := ⟨D.numCircles s - 1, by have := hD s; omega⟩
  rw [hk, Nat.add_sub_cancel, hn]
  have e1 : (-T 1 : ℤ[T;T⁻¹]) ^ p = (-1) ^ p * T p := by
    rw [neg_pow, T_pow, mul_one]
  have e2 : (-T (-1) : ℤ[T;T⁻¹]) ^ (2 * m) = T (-(2 * (m : ℤ))) := by
    rw [neg_pow, T_pow, Even.neg_one_pow ⟨m, by ring⟩, one_mul]
    congr 1
    push_cast
    ring
  have e3 : (-T 1 : ℤ[T;T⁻¹]) ^ b = (-1) ^ b * T b := by
    rw [neg_pow, T_pow, mul_one]
  have e4 : (-(-T 1) - -T (-1) : ℤ[T;T⁻¹]) = T 1 + T (-1) := by ring
  rw [e1, e2, e3, e4, zsmul_eq_mul]
  have e5 : (T ((p : ℤ) - 2 * (m : ℤ) + (b : ℤ)) : ℤ[T;T⁻¹]) =
      T (p : ℤ) * T (-(2 * (m : ℤ))) * T (b : ℤ) := by
    rw [← T_add, ← T_add]
    congr 1
  rw [e5, pow_add, pow_add]
  push_cast
  rcases Nat.even_or_odd p with hpe | hpo
  · rw [hpe.neg_one_pow]
    ring
  · rw [hpo.neg_one_pow]
    ring

end LinkPoly
