/-
The weight of a crossing in the coloured vertex sum is an entry of the crossing matrix of quantum
`sl₂`.
-/
import Canon.Lemmas.ColoredJones.Tail.CrossingWeight
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Published3.QuantumSl2.CrossingMatrix

/-!
# The weight of a crossing and the crossing matrix of quantum `sl₂`

In the coloured vertex sum of a diagram, in a ring with units `η` and `A` with `η ^ 4 = -A ^ 2`, the
weight of a crossing of an under strand of colour `i` and an over strand of colour `j` is an entry
of the R-matrix of quantum `sl₂` on `V_j ⊗ V_i`, or of its inverse, times the power of `η` by which
the number of transferred strands turns.

## Main results

* `Published3.Links.CrossingMatrix.crossingKernel_eq`
-/

open Diagram.PD PowerSeries QuantumGroup

namespace Published3.Links.CrossingMatrix

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- The factor `1 - X ^ n` at `X = A ^ (-4)` is a multiple of the quantum integer. -/
theorem qBracket_eq_qInt (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (n : ℕ) :
    qBracket φ n = ((A ^ (-2 * (n : ℤ)) : Rˣ) : R) *
      ((((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) * qInt (A ^ 2) n) := by
  have h : ∀ m : ℤ, (A ^ 2) ^ m = A ^ (2 * m) := fun m => by rw [zpow_mul]; rfl
  rw [sub_inv_mul_qInt, mul_sub, h, h, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    qBracket, map_sub, map_pow, map_one, hφ, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast (A ^ (-4 : ℤ)), ← zpow_mul, show -2 * (n : ℤ) + 2 * n = 0 by ring,
    show -2 * (n : ℤ) + 2 * -n = -4 * n by ring,
    zpow_zero, Units.val_one]

/-- `(q)_n` at `q = A ^ (-4)` is a multiple of the quantum factorial. -/
private theorem qUnit_eq (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (n : ℕ) :
    (qUnit φ n : R) = ((A ^ (-((n : ℤ) * (n + 1))) : Rˣ) : R) *
      ((((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ n * qFactorial (A ^ 2) n) := by
  induction n with
  | zero => simp [qUnit_zero]
  | succ n ih =>
    have h : ((A ^ (-(((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) + 1))) : Rˣ) : R) =
        ((A ^ (-((n : ℤ) * (n + 1))) : Rˣ) : R) * ((A ^ (-2 * ((n + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [qUnit_succ, ih, qBracket_eq_qInt hφ, h, qFactorial_succ]
    push_cast
    ring

/-- The quotient of `q`-factorials in the weight of a crossing, in quantum binomial coefficients. -/
private theorem crossingRatio_eq (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (u k w : ℕ) :
    crossingRatio φ u k w = ((A ^ (-(2 * u * k + 2 * w * k + k * (k + 1) : ℤ)) : Rˣ) : R) *
      ((((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k * qFactorial (A ^ 2) k *
        qBinomial (A ^ 2) (u + k) k * qBinomial (A ^ 2) (w + k) k) := by
  have h1 := qBinomial_mul_qFactorial (A ^ 2) (Nat.le_add_left k u)
  have h2 := qBinomial_mul_qFactorial (A ^ 2) (Nat.le_add_left k w)
  rw [Nat.add_sub_cancel] at h1 h2
  have hm : ((A ^ (-(((u + k : ℕ) : ℤ) * ((u + k : ℕ) + 1))) : Rˣ) : R) *
      ((A ^ (-(((w + k : ℕ) : ℤ) * ((w + k : ℕ) + 1))) : Rˣ) : R) =
      ((A ^ (-(2 * u * k + 2 * w * k + k * (k + 1) : ℤ)) : Rˣ) : R) *
        (((A ^ (-((k : ℤ) * (k + 1))) : Rˣ) : R) * ((A ^ (-((u : ℤ) * (u + 1))) : Rˣ) : R) *
          ((A ^ (-((w : ℤ) * (w + 1))) : Rˣ) : R)) := by
    simp only [← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  rw [crossingRatio, Units.val_mul, Units.mul_inv_eq_iff_eq_mul]
  simp only [Units.val_mul, qUnit_eq hφ, ← h1, ← h2]
  linear_combination (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ (u + k + (w + k)) *
    (qBinomial (A ^ 2) (u + k) k * (qFactorial (A ^ 2) k * qFactorial (A ^ 2) u)) *
    (qBinomial (A ^ 2) (w + k) k * (qFactorial (A ^ 2) k * qFactorial (A ^ 2) w)) * hm

/-- A power of `A ^ 2` with a triangular number as exponent. -/
private theorem sq_pow_choose (A : Rˣ) (k : ℕ) :
    ((A ^ 2 : Rˣ) : R) ^ k.choose 2 = ((A ^ ((k : ℤ) * (k - 1)) : Rˣ) : R) := by
  have h : ((2 * k.choose 2 : ℕ) : ℤ) = k * (k - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, Nat.cast_add, ih]
      push_cast
      ring
  rw [← h, zpow_natCast, pow_mul]
  exact (Units.val_pow_eq_pow_val _ _).symm

/-- The coefficients of the R-matrix and of its inverse. -/
private theorem coeff_eq (A : Rˣ) (k : ℕ) :
    SlTwoCrossing.coeff A 1 k = ((A ^ ((k : ℤ) * (k - 1)) : Rˣ) : R) *
      ((((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k * qFactorial (A ^ 2) k) ∧
    SlTwoCrossing.coeff A (-1) k = (-1) ^ k * ((A ^ (-((k : ℤ) * (k - 1))) : Rˣ) : R) *
      ((((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k * qFactorial (A ^ 2) k) := by
  constructor
  · simp only [SlTwoCrossing.coeff, Units.val_one, zpow_one, zpow_neg, sq_pow_choose]
    ring
  · have h : (((A ^ 2)⁻¹ : Rˣ) : R) - ((A ^ 2 : Rˣ) : R) =
        -1 * (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) := by ring
    have h' := sq_pow_choose A⁻¹ k
    rw [inv_pow, inv_zpow'] at h'
    simp only [SlTwoCrossing.coeff, Units.val_neg, Units.val_one, neg_neg, zpow_one, zpow_neg, h',
      h, mul_pow]
    ring

/-- The weight in the numbers of strands. -/
private theorem crossingValue_eq (hη : η ^ 4 = -A ^ 2) (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R))
    (u k w y z : ℕ) :
    crossingValue η A φ false u k w y z = ((η ^ (2 * (k : ℤ)) : Rˣ) : R) *
      (((A ^ SlTwoCrossing.cartanExponent 1 (y + k + w) (u + k + z) y (u + k) : Rˣ) : R) *
        SlTwoCrossing.coeff A 1 k * qBinomial (A ^ 2) (w + k) k * qBinomial (A ^ 2) (u + k) k) ∧
    crossingValue η A φ true u k w y z = ((η ^ (-2 * (k : ℤ)) : Rˣ) : R) *
      (((A ^ SlTwoCrossing.cartanExponent (-1) (y + k + w) (u + k + z) (y + k) u : Rˣ) : R) *
        SlTwoCrossing.coeff A (-1) k * qBinomial (A ^ 2) (w + k) k *
          qBinomial (A ^ 2) (u + k) k) := by
  constructor
  · have h : monomialAt η A (crossingExponent false u k w y z) (2 * k) *
        ((A ^ (-(2 * u * k + 2 * w * k + k * (k + 1) : ℤ)) : Rˣ) : R) =
        ((η ^ (2 * (k : ℤ)) : Rˣ) : R) *
          (((A ^ SlTwoCrossing.cartanExponent 1 (y + k + w) (u + k + z) y (u + k) : Rˣ) : R) *
            ((A ^ ((k : ℤ) * (k - 1)) : Rˣ) : R)) := by
      rw [monomialAt]
      simp only [← Units.val_mul]
      rw [mul_comm (A ^ _) (η ^ _), mul_assoc, ← zpow_add, ← zpow_add]
      congr 3
      simp only [crossingExponent, SlTwoCrossing.cartanExponent, cond_false, Units.val_one]
      push_cast
      ring
    rw [crossingValue, crossingRatio_eq hφ, (coeff_eq A k).1]
    linear_combination ((((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k * qFactorial (A ^ 2) k *
      qBinomial (A ^ 2) (u + k) k * qBinomial (A ^ 2) (w + k) k) * h
  · have h4 : η ^ (2 * (k : ℤ)) = η ^ (-2 * (k : ℤ)) * ((-1) ^ k * A ^ (2 * (k : ℤ))) := by
      rw [show A ^ (2 * (k : ℤ)) = (A ^ 2) ^ k by rw [zpow_mul, zpow_natCast]; rfl, ← neg_pow, ← hη,
        ← pow_mul, ← zpow_natCast η, ← zpow_add]
      congr 1
      push_cast
      ring
    have h : monomialAt η A (crossingExponent true u k w y z) (2 * k) *
        ((A ^ (-(2 * u * k + 2 * w * k + k * (k + 1) : ℤ)) : Rˣ) : R) =
        ((η ^ (-2 * (k : ℤ)) : Rˣ) : R) *
          (((A ^ SlTwoCrossing.cartanExponent (-1) (y + k + w) (u + k + z) (y + k) u : Rˣ) : R) *
            ((-1) ^ k * ((A ^ (-((k : ℤ) * (k - 1))) : Rˣ) : R))) := by
      have h1 : ((-1) ^ k : R) = (((-1) ^ k : Rˣ) : R) := by simp
      rw [monomialAt, h4, h1]
      simp only [← Units.val_mul]
      rw [mul_left_comm (A ^ _), mul_assoc (η ^ _), mul_left_comm (A ^ _) ((-1) ^ k),
        mul_left_comm (A ^ _) ((-1) ^ k), mul_assoc ((-1) ^ k), ← zpow_add, ← zpow_add, ← zpow_add]
      congr 4
      simp only [crossingExponent, SlTwoCrossing.cartanExponent, cond_true, Units.val_neg,
        Units.val_one]
      push_cast
      ring
    rw [crossingValue, crossingRatio_eq hφ, (coeff_eq A k).2]
    linear_combination ((((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) ^ k * qFactorial (A ^ 2) k *
      qBinomial (A ^ 2) (u + k) k * qBinomial (A ^ 2) (w + k) k) * h

/-- **The weight of a crossing is an entry of the crossing matrix of quantum `sl₂`.** At the one
kind of crossing it is the entry of the R-matrix on `V_j ⊗ V_i`, the over strand first, from the
counts of the arriving to those of the leaving arcs, and at the other kind the entry of the inverse
matrix, up to a power of `η` whose exponent is twice the number of transferred strands. -/
theorem crossingKernel_eq (hη : η ^ 4 = -A ^ 2) (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (pos : Bool)
    {i j : ℕ} (u x : Fin (i + 1)) (v y : Fin (j + 1)) :
    crossingKernel η A φ pos i j u v x y =
      ((η ^ (2 * (bif pos then -1 else 1) * ((x : ℤ) - u)) : Rˣ) : R) *
        SlTwoCrossing.matrix A (bif pos then -1 else 1) j i (y, x) (v, u) := by
  rw [SlTwoCrossing.matrix]
  by_cases h : y ≤ v ∧ (y : ℕ) + x = v + u
  swap
  · rw [if_neg h, mul_zero, crossingKernel_eq_zero]
    exact fun h' => h ⟨by rw [Fin.le_def]; omega, by omega⟩
  obtain ⟨h1, h2⟩ := h
  rw [if_pos ⟨h1, h2⟩]
  rw [Fin.le_def] at h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ v.2)
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ x.2)
  have hx : (x : ℕ) = u + k := by omega
  have h3 := crossingValue_eq hη hφ u k w y z
  simp only [← hx, ← hk, ← hz, ← hw] at h3
  rw [crossingKernel_of_eq pos hx hk hz hw]
  simp only [show (v : ℕ) - y = k by omega, show j - y = w + k by omega]
  have hxu : (x : ℤ) - u = k := by omega
  cases pos
  · simpa [hxu] using h3.1
  · simpa [hxu] using h3.2

end Published3.Links.CrossingMatrix
