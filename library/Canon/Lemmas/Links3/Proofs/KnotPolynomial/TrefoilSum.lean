import Canon.Bridge.Proofs.Braid.Group
import Canon.Braid.Torus
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Trefoil.ColoredJones
import Canon.Published3.ColouredJones.TrefoilSum

/-!
# The sum and the braid of the trefoil

The coloured Jones polynomials of the trefoil are known as two different sums.
`Canon.Trefoil.trefoilSum` comes from the closed braid `σ₁³`, `Published3.leftTrefoilSum` is the
formula of Habiro and Le.  Both satisfy the same recurrence in the colour, so they agree, up to the
value on the unknot and the choice of the variable.

## Main results

* `Published3.Links.TrefoilSum.leftTrefoilSum_succ`: the recurrence.
* `Published3.Links.TrefoilSum.trefoilSum_eq`: the two sums.
* `Published3.Links.TrefoilSum.groupEquiv_torusBraid`: the braid `σ₁³` is a torus braid.
-/

open Finset LaurentPolynomial

namespace Published3.Links.TrefoilSum

section Recurrence

variable {R : Type*} [CommRing R]

/-- The last factor of a q-Pochhammer symbol. -/
theorem qPochhammer_succ (x q : R) (m : ℕ) :
    Ring.qPochhammer x q (m + 1) = Ring.qPochhammer x q m * (1 - x * q ^ m) :=
  prod_range_succ _ m

/-- The first factor of a q-Pochhammer symbol. -/
theorem qPochhammer_succ' (x q : R) (m : ℕ) :
    Ring.qPochhammer x q (m + 1) = (1 - x) * Ring.qPochhammer (x * q) q m := by
  rw [Ring.qPochhammer, prod_range_succ', pow_zero, mul_one, mul_comm, Ring.qPochhammer]
  exact congrArg _ (prod_congr rfl fun j _ => by ring)

/-- **The recurrence of the sum for the trefoil**: for the values `J n` of `leftTrefoilSum`,
`(1 - q ^ (n + 1)) J (n + 1) + q ^ (3 n + 2) (1 - q ^ n) J n = q ^ n - q ^ (3 n + 1)`. -/
theorem leftTrefoilSum_succ (q : Rˣ) (n : ℕ) :
    (1 - (q : R) ^ (n + 1)) * leftTrefoilSum q (n + 1) +
      (q : R) ^ (3 * n + 2) * (1 - (q : R) ^ n) * leftTrefoilSum q n =
        (q : R) ^ n - (q : R) ^ (3 * n + 1) := by
  set a : R := (q : R) ^ n with ha
  set u : R := ((q ^ (-n : ℤ) : Rˣ) : R) with hu
  have hau : a * u = 1 := by
    rw [ha, hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one]
  let Q : ℕ → R := fun m => Ring.qPochhammer (a * q) (q : R) m * Ring.qPochhammer u (q : R) m
  have hQ (m : ℕ) : Q (m + 1) = Q m * ((1 - a * q * q ^ m) * (1 - u * q ^ m)) := by
    simp only [Q, qPochhammer_succ]
    ring
  have h1 : (1 - (q : R) ^ (n + 1)) * leftTrefoilSum q (n + 1) =
      ∑ m ∈ range (n + 1), (q : R) ^ m * (1 - a * q * q ^ m) * Q m := by
    have e1 : ((q ^ (n + 1 + 1) : Rˣ) : R) = a * q * q := by
      rw [Units.val_pow_eq_pow_val, pow_succ, pow_succ]
    have e2 : ((q ^ (1 - (n + 1 : ℕ) : ℤ) : Rˣ) : R) = u := by
      rw [hu, Nat.cast_succ, sub_add_cancel_right]
    rw [leftTrefoilSum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have key : (1 - a * q) * Ring.qPochhammer (a * q * q) (q : R) m =
        Ring.qPochhammer (a * q) (q : R) m * (1 - a * q * q ^ m) := by
      rw [← qPochhammer_succ', qPochhammer_succ]
    rw [e1, e2, pow_succ]
    linear_combination (q : R) ^ m * Ring.qPochhammer u (q : R) m * key
  have h2 : (1 - u) * leftTrefoilSum q n =
      ∑ m ∈ range (n + 1), (q : R) ^ m * (1 - u * q ^ m) * Q m := by
    have e1 : ((q ^ (n + 1) : Rˣ) : R) = a * q := by rw [Units.val_pow_eq_pow_val, pow_succ]
    have e2 : ((q ^ (1 - n : ℤ) : Rˣ) : R) = u * q := by
      rw [hu, sub_eq_neg_add, zpow_add_one, Units.val_mul]
    rw [sum_range_succ, mul_comm u, hau, sub_self, mul_zero, zero_mul, add_zero, leftTrefoilSum,
      mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have key : (1 - u) * Ring.qPochhammer (u * q) (q : R) m =
        Ring.qPochhammer u (q : R) m * (1 - u * q ^ m) := by
      rw [← qPochhammer_succ', qPochhammer_succ]
    rw [e1, e2]
    linear_combination (q : R) ^ m * Ring.qPochhammer (a * q) (q : R) m * key
  have h3 : ∑ m ∈ range (n + 1), (q : R) ^ m * (1 - a * q * q ^ m) * Q m -
      a ^ 4 * q ^ 2 * ∑ m ∈ range (n + 1), (q : R) ^ m * (1 - u * q ^ m) * Q m =
        a - a ^ 3 * q := by
    have h4 : Q (n + 1) = 0 := by rw [hQ, mul_comm u, hau, sub_self, mul_zero, mul_zero]
    have h5 : Q 0 = 1 := by simp [Q, Ring.qPochhammer]
    have h6 := sum_range_sub (fun m => (a ^ 3 * q - a) * Q m) (n + 1)
    rw [h4, h5, mul_zero, zero_sub, mul_one, neg_sub] at h6
    rw [← h6, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [hQ]
    linear_combination -(q : R) ^ m * (1 - a ^ 2 * q - a * q * q ^ m) * Q m * hau
  have h4 : (q : R) ^ (3 * n + 1) = a ^ 3 * q := by rw [ha, pow_succ, mul_comm 3, pow_mul]
  have h5 : (q : R) ^ (3 * n + 2) = a ^ 3 * q ^ 2 := by rw [ha, pow_add, mul_comm 3, pow_mul]
  rw [h4, h5]
  linear_combination h1 - a ^ 4 * q ^ 2 * h2 + h3 - a ^ 3 * q ^ 2 * leftTrefoilSum q n * hau

end Recurrence

open Canon.Trefoil

/-- **The sums for the trefoil agree**: the sum for the closed braid `σ₁³` in the colour `n` is the
formula of Habiro and Le at `q = A ^ (-4)`, times the factor `A ^ (2 n) - A ^ (-2 n)` by which the
two differ on the unknot. -/
theorem trefoilSum_eq (n : ℕ) :
    trefoilSum n = qSub n * leftTrefoilSum (isUnit_T (R := ℤ) (-4)).unit n := by
  induction n with
  | zero => simp [trefoilSum, leftTrefoilSum]
  | succ n ih =>
    have h1 := trefoilSum_succ n
    have h2 := leftTrefoilSum_succ (isUnit_T (R := ℤ) (-4)).unit n
    rw [ih] at h1
    simp only [IsUnit.unit_spec, T_pow] at h2
    have h3 : qSub ((n + 1 : ℕ) : ℤ) = T (2 * n + 2) * (1 - T (((n + 1 : ℕ) : ℤ) * -4)) := by
      rw [qSub, mul_sub, mul_one, ← T_add]
      push_cast
      ring_nf
    have h4 : (T (-12 * n - 6) * qSub n : ℤ[T;T⁻¹]) =
        T (2 * n + 2) * (T (((3 * n + 2 : ℕ) : ℤ) * -4) * (1 - T ((n : ℤ) * -4))) := by
      rw [qSub]
      simp only [mul_sub, mul_one, ← T_add]
      push_cast
      ring_nf
    have h5 : (T (-2 * n + 2) - T (-10 * n - 2) : ℤ[T;T⁻¹]) =
        T (2 * n + 2) * (T ((n : ℤ) * -4) - T (((3 * n + 1 : ℕ) : ℤ) * -4)) := by
      simp only [mul_sub, ← T_add]
      push_cast
      ring_nf
    rw [h3]
    linear_combination h1 + h5 - T (2 * n + 2) * h2 -
      leftTrefoilSum (isUnit_T (R := ℤ) (-4)).unit n * h4

/-- **The braid of the trefoil**: the word `σ₁³` is the torus braid on two strands with three
twists. -/
theorem groupEquiv_torusBraid :
    Bridge.Braid.groupEquiv 2 (Braid.torusBraid 2 3) = Canon.BraidGroup.ofWord word := by
  have h : Braid.torusBraid 2 3 = Braid.BraidGroup.σ (0 : Fin (2 - 1)) ^ 3 := by
    simp [Braid.torusBraid, List.finRange_succ]
  rw [h, map_pow, Bridge.Braid.groupEquiv_σ]
  rfl

end Published3.Links.TrefoilSum
