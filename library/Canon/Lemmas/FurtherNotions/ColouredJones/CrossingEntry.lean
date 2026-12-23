/-
The weights of a crossing in the coloured vertex sum are the entries of the braiding.
-/
import Canon.ColoredJones.Braid
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.Tail.CrossingWeight
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# The crossing weights of the bracket and the braiding of quantum `sl₂`

The bracket of a diagram whose circles carry Chebyshev polynomials is a sum over the ways in which
strands turn at the crossings, with the weights `Diagram.PD.crossingKernel`.  These weights are the
entries of the matrices by which the generators of the braid groups act on the tensor powers of a
Verma module of quantum `sl₂`, at `T = A`; the root `η` only distributes powers of `A ^ 2` over the
ends of a crossing.

## Main results

* `FurtherNotions.ColouredJones.zpow_mul_crossingKernel_false` and
  `FurtherNotions.ColouredJones.zpow_mul_crossingKernel_true`: the weights of the two kinds of crossings
  are the entries of `ColoredJones.bMinus` and `ColoredJones.bPlus`.
-/

open Finset PowerSeries LaurentPolynomial QuantumGroup ColoredJones Diagram.PD

noncomputable section

namespace FurtherNotions.ColouredJones

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}
  (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R))

include hφ in
/-- The difference `A ^ (2 n) - A ^ (-2 n)` is `A ^ (2 n) (1 - q ^ n)`. -/
theorem zpow_sub_zpow_eq_qBracket (n : ℕ) :
    ((A ^ (2 * (n : ℤ)) : Rˣ) : R) - ((A ^ (-(2 * (n : ℤ))) : Rˣ) : R) =
      ((A ^ (2 * (n : ℤ)) : Rˣ) : R) * qBracket φ n := by
  have h : φ X ^ n = ((A ^ (-4 * (n : ℤ)) : Rˣ) : R) := by
    rw [hφ, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  rw [qBracket, map_sub, map_one, map_pow, h, mul_sub, mul_one, ← Units.val_mul, ← zpow_add]
  congr 4
  ring

include hφ in
/-- The falling product of the differences `A ^ (2 i) - A ^ (-2 i)`. -/
theorem eval₂_braceFactorial (m k : ℕ) :
    eval₂ (Int.castRingHom R) A (braceFactorial ((m : ℤ) + k) k) =
      ((A ^ ((k : ℤ) * (2 * m + k + 1)) * (qUnit φ (m + k) * (qUnit φ m)⁻¹) : Rˣ) : R) := by
  induction k with
  | zero => simp [braceFactorial]
  | succ k ih =>
    have h1 : braceFactorial ((m : ℤ) + (k + 1 : ℕ)) (k + 1) =
        brace ((m + k + 1 : ℕ) : ℤ) * braceFactorial ((m : ℤ) + k) k := by
      rw [braceFactorial, prod_range_succ', mul_comm, braceFactorial]
      refine congrArg₂ _ (congrArg _ (by push_cast; ring)) (prod_congr rfl fun i _ => ?_)
      exact congrArg _ (by push_cast; ring)
    rw [h1, map_mul, ih, brace, map_sub, eval₂_T, eval₂_T, zpow_sub_zpow_eq_qBracket hφ]
    have h2 := qUnit_succ (φ := φ) (m + k)
    rw [← Nat.add_assoc, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, h2]
    have h3 : A ^ (((k + 1 : ℕ) : ℤ) * (2 * m + (k + 1 : ℕ) + 1)) =
        A ^ (2 * ((m + k + 1 : ℕ) : ℤ)) * A ^ ((k : ℤ) * (2 * m + k + 1)) := by
      rw [← zpow_add]
      congr 1
      push_cast
      ring
    rw [h3, Units.val_mul]
    ring

include hφ in
/-- The Gaussian binomial coefficients as quotients of `q`-factorials. -/
theorem eval₂_qBinomial (m k : ℕ) :
    eval₂ (Int.castRingHom R) A (qBinomial v (m + k) k) =
      ((A ^ (2 * (m : ℤ) * k) * (qUnit φ (m + k) * (qUnit φ m * qUnit φ k)⁻¹) : Rˣ) : R) := by
  have h1 := congrArg (eval₂ (Int.castRingHom R) A) (braceFactorial_natCast (m + k) k)
  have h2 := congrArg (eval₂ (Int.castRingHom R) A) (braceFactorial_natCast k k)
  have h3 := eval₂_braceFactorial hφ 0 k
  have h4 := eval₂_braceFactorial hφ m k
  simp only [Nat.cast_zero, zero_add, mul_zero, qUnit_zero, inv_one, mul_one] at h3
  push_cast at h1
  rw [← mul_assoc, map_mul] at h1
  rw [qBinomial_self, mul_one] at h2
  rw [← h2, h3, h4] at h1
  refine (Units.mul_right_inj _).1 (h1.symm.trans ?_)
  have h5 : A ^ ((k : ℤ) * (2 * m + k + 1)) = A ^ ((k : ℤ) * (k + 1)) * A ^ (2 * (m : ℤ) * k) := by
    rw [← zpow_add]
    congr 1
    ring
  rw [← Units.val_mul, h5, mul_inv]
  refine congrArg _ ?_
  calc A ^ ((k : ℤ) * (k + 1)) * A ^ (2 * (m : ℤ) * k) * (qUnit φ (m + k) * (qUnit φ m)⁻¹)
    _ = A ^ ((k : ℤ) * (k + 1)) * A ^ (2 * (m : ℤ) * k) * (qUnit φ (m + k) * (qUnit φ m)⁻¹) *
          (qUnit φ k * (qUnit φ k)⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = _ := by ac_rfl

/-- The products of the factors of a crossing weight and of an entry of the braiding agree when
their powers do. -/
theorem mul_weight_eq {G : Type*} [CommGroup G] {p q r e x y z s t k l m : G} (h1 : p * q = r)
    (h2 : e = x * (y * z)) :
    p * (e * q * (s * t * (k * l * m)⁻¹)) = r * x * (y * (s * (l * k)⁻¹)) * (z * (t * m⁻¹)) := by
  subst h1 h2
  simp only [mul_inv]
  ac_rfl

include hφ in
/-- The weight of a crossing of the one kind is the entry of the inverse braiding. -/
theorem zpow_mul_crossingKernel_false {N a b c d : ℕ} (hb : b ≤ N) (hd : d ≤ N) :
    ((η ^ (2 * ((c : ℤ) - b)) : Rˣ) : R) * crossingKernel η A φ false N N a b d c =
      eval₂ (Int.castRingHom R) A (bMinus (N + 1) (N + 1) a b c d) := by
  rw [bMinus]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain rfl : d = a + k := by omega
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hd
    have hz' : (z : ℤ) = c + w - a := by omega
    rw [crossingKernel_of_eq false rfl rfl hz rfl, fMinus, Nat.add_sub_cancel_left,
      show ((c + k + w + 1 : ℕ) : ℤ) - 1 + k - (c + k : ℕ) = (w : ℤ) + k by push_cast; ring,
      map_mul, map_mul, eval₂_T, eval₂_qBinomial hφ, eval₂_braceFactorial hφ, crossingValue,
      crossingRatio, monomialAt, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul]
    refine congrArg _ ?_
    have h1 : η ^ (2 * ((c : ℤ) - (c + k : ℕ))) * η ^ (2 * (k : ℤ)) = 1 := by
      rw [← zpow_add, ← zpow_zero η]
      congr 1
      push_cast
      ring
    have h2 : A ^ crossingExponent false a k w c z =
        A ^ (((((c + k + w + 1 : ℕ) : ℤ) - 1 - 2 * a - 2 * k) *
          (((c + k + w + 1 : ℕ) : ℤ) - 1 - 2 * (c + k : ℕ) + 2 * k)) + k * ((k : ℤ) - 1)) *
        (A ^ (2 * (a : ℤ) * k) * A ^ ((k : ℤ) * (2 * w + k + 1))) := by
      rw [← zpow_add, ← zpow_add, crossingExponent, hz']
      congr 1
      push_cast
      simp only [cond_false]
      ring
    rw [mul_weight_eq h1 h2, one_mul]
  · rw [crossingKernel_eq_zero _ (by omega), mul_zero, map_zero]

include hφ in
/-- The weight of a crossing of the other kind is the entry of the braiding. -/
theorem zpow_mul_crossingKernel_true (hη : η ^ 4 = -A ^ 2) {N a b c d : ℕ} (ha : a ≤ N)
    (hc : c ≤ N) :
    ((η ^ (2 * ((c : ℤ) - b)) : Rˣ) : R) * crossingKernel η A φ true N N b a c d =
      eval₂ (Int.castRingHom R) A (bPlus (N + 1) (N + 1) a b c d) := by
  rw [bPlus]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain rfl : a = d + k := by omega
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hc
    have hz' : (z : ℤ) = d + w - b := by omega
    have hs : (-1 : R) = ((-1 : Rˣ) : R) := by simp
    rw [crossingKernel_of_eq true rfl rfl hz rfl, fPlus, Nat.add_sub_cancel_left,
      show ((d + k + w + 1 : ℕ) : ℤ) - 1 + k - (d + k : ℕ) = (w : ℤ) + k by push_cast; ring,
      map_mul, map_mul, map_mul, map_pow, map_neg, map_one, eval₂_T, eval₂_qBinomial hφ,
      eval₂_braceFactorial hφ, crossingValue, crossingRatio, monomialAt, hs,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      ← Units.val_mul, ← Units.val_mul]
    refine congrArg _ ?_
    have h1 : η ^ (2 * (((b + k : ℕ) : ℤ) - b)) * η ^ (2 * (k : ℤ)) =
        (-1) ^ k * A ^ (2 * (k : ℤ)) := by
      have h3 : (-A ^ 2) ^ k = (-1) ^ k * A ^ (2 * (k : ℤ)) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
        rfl
      rw [← h3, ← hη, ← pow_mul, ← zpow_natCast, ← zpow_add]
      congr 1
      push_cast
      ring
    have h2 : A ^ crossingExponent true b k w d z =
        A ^ (-((((d + k + w + 1 : ℕ) : ℤ) - 1 - 2 * (d + k : ℕ)) *
          (((d + k + w + 1 : ℕ) : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1)) - 2 * k) *
        (A ^ (2 * (b : ℤ) * k) * A ^ ((k : ℤ) * (2 * w + k + 1))) := by
      rw [← zpow_add, ← zpow_add, crossingExponent, hz']
      congr 1
      push_cast
      simp only [cond_true]
      ring
    rw [mul_weight_eq h1 h2, zpow_sub, mul_assoc ((-1) ^ k), mul_inv_cancel_comm_assoc]
  · rw [crossingKernel_eq_zero _ (by omega), mul_zero, map_zero]

end FurtherNotions.ColouredJones
