/-
Quantum factorials of integers and the sum of Saalschütz.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Saalschutz
import Mathlib.Tactic.FieldSimp

/-!
# Quantum factorials of integers

Over a field in which no quantum integer `[n]`, `n ≥ 1`, vanishes, the rising products are
quotients of quantum factorials.  With the reciprocal factorial `0` at negative integers this holds
without any condition on the sign, and so do the sum of Vandermonde and the two forms of the sum of
Saalschütz.

## Main definitions

* `FurtherTheory.QuantumSixJ.fac`, `FurtherTheory.QuantumSixJ.ifac`: the quantum factorial of an
  integer and its reciprocal.

## Main results

* `FurtherTheory.QuantumSixJ.sum_fac_one`, `FurtherTheory.QuantumSixJ.sum_fac_three`,
  `FurtherTheory.QuantumSixJ.sum_fac_two`
-/

open Finset QuantumGroup

namespace FurtherTheory.QuantumSixJ

variable {K : Type*} [Field K] (v : Kˣ)

/-- The quantum factorial of an integer, `1` at negative ones. -/
def fac (z : ℤ) : K :=
  qFactorial v z.toNat

/-- The reciprocal quantum factorial of an integer, `0` at negative ones. -/
def ifac (z : ℤ) : K :=
  if 0 ≤ z then (qFactorial v z.toNat)⁻¹ else 0

/-- The factorial at a natural number. -/
theorem fac_natCast (n : ℕ) : fac v n = qFactorial v n := rfl

/-- The reciprocal factorial at a natural number. -/
theorem ifac_natCast (n : ℕ) : ifac v n = (qFactorial v n)⁻¹ :=
  if_pos (Int.natCast_nonneg n)

/-- The reciprocal factorial at a negative integer. -/
theorem ifac_of_neg {z : ℤ} (h : z < 0) : ifac v z = 0 :=
  if_neg (not_le.2 h)

variable {v} (hv : ∀ n : ℕ, n ≠ 0 → qInt v n ≠ 0)

include hv

/-- No quantum factorial vanishes. -/
theorem qFactorial_ne_zero (n : ℕ) : qFactorial v n ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => by simpa using hv (i + 1) i.succ_ne_zero

/-- No factorial of an integer vanishes. -/
theorem fac_ne_zero (z : ℤ) : fac v z ≠ 0 :=
  qFactorial_ne_zero hv _

/-- The reciprocal factorial is the inverse of the factorial. -/
theorem fac_mul_ifac {z : ℤ} (h : 0 ≤ z) : fac v z * ifac v z = 1 := by
  rw [fac, ifac, if_pos h, mul_inv_cancel₀ (qFactorial_ne_zero hv _)]

/-- A rising product as a quotient of factorials. -/
theorem rise_add_one {z : ℤ} {n : ℕ} (h : 0 ≤ z + n) :
    rise v (z + 1) n = fac v (z + n) * ifac v z := by
  rcases lt_or_ge z 0 with hz | hz
  · rw [ifac_of_neg v hz, mul_zero]
    refine prod_eq_zero (i := (-z - 1).toNat) (mem_range.2 (by omega)) ?_
    rw [show z + 1 + ((-z - 1).toNat : ℤ) = 0 by omega, qInt_zero]
  · clear h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [ifac_natCast, ← Nat.cast_add, fac_natCast, eq_mul_inv_iff_mul_eq₀ (qFactorial_ne_zero hv _)]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [rise_succ, mul_right_comm, ih, ← add_assoc, qFactorial_succ]
      congr 2
      push_cast
      ring

/-- A falling product as a quotient of factorials. -/
theorem rise_neg {z : ℤ} (h : 0 ≤ z) (n : ℕ) :
    rise v (-z) n = (-1) ^ n * (fac v z * ifac v (z - n)) := by
  rcases lt_or_ge (z - n) 0 with hz | hz
  · rw [ifac_of_neg v hz, mul_zero, mul_zero]
    refine prod_eq_zero (i := z.toNat) (mem_range.2 (by omega)) ?_
    rw [show -z + (z.toNat : ℤ) = 0 by omega, qInt_zero]
  · induction n with
    | zero => simp [fac_mul_ifac hv h]
    | succ n ih =>
      have h1 : ifac v (z - (n + 1 : ℕ)) = qInt v (z - n) * ifac v (z - n) := by
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hz
        rw [hm, show z - n = ((m + 1 : ℕ) : ℤ) by push_cast at hm ⊢; omega, ifac_natCast,
          ifac_natCast, qFactorial_succ, mul_inv, Nat.cast_succ]
        have := hv (m + 1) m.succ_ne_zero
        rw [Nat.cast_succ] at this
        field_simp
      rw [rise_succ, ih (by omega), h1, show -z + (n : ℤ) = -(z - n) by ring, qInt_neg]
      ring

/-- The binomial coefficient as a quotient of factorials. -/
theorem qBinomial_eq_fac (i j : ℕ) :
    qBinomial v (i + j) i = fac v (i + j) * (ifac v i * ifac v j) := by
  have h := qBinomial_mul_qFactorial v (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at h
  rw [ifac_natCast, ifac_natCast, ← mul_inv, eq_mul_inv_iff_mul_eq₀ (mul_ne_zero
    (qFactorial_ne_zero hv _) (qFactorial_ne_zero hv _)), h]
  rfl

/-- **The sum of Vandermonde** in quantum factorials. -/
theorem sum_fac_one {e b m : ℕ} {n : ℤ} (he : n ≤ e) (hm : n ≤ m) :
    ∑ i ∈ range (m + 1), ((v ^ (-(i * (e + b + 2 - n))) : Kˣ) : K) *
        (fac v (b + i) * fac v (e - i) * (ifac v i * ifac v (n - i))) =
      ((v ^ (-(n * (b + 1))) : Kˣ) : K) * (fac v (e - n) * fac v b * fac v (e + b + 1) *
        (ifac v n * ifac v (e + b + 1 - n))) := by
  rcases lt_or_ge n 0 with h0 | h0
  · rw [sum_eq_zero, ifac_of_neg v h0]
    · ring
    · intro i _
      rw [ifac_of_neg v (show n - i < 0 by omega)]
      ring
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [← sum_range_add_sum_Ico _ (show n + 1 ≤ m + 1 by omega), sum_eq_zero (s := Ico _ _), add_zero,
    ← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      ((v ^ (-(i * (e + b + 2 - n)) : ℤ) : Kˣ) : K) *
        (fac v (b + i) * fac v (e - i) * (ifac v i * ifac v (n - i)))), ← Nat.sum_antidiagonal_swap]
  · have h := sum_vandermonde v n (e - n + 1) (-(b + n))
    have h1 : ∀ p ∈ antidiagonal n, (-1) ^ p.1 *
        ((v ^ (-(p.1 * (-(b + n) - (e - n + 1) + n - 1) : ℤ)) : Kˣ) : K) *
          qBinomial v (p.1 + p.2) p.1 * rise v (e - n + 1) p.1 * rise v (-(b + n) + p.1) p.2 =
        (-1) ^ n * ((v ^ (n * (e + b + 2 - n) : ℤ) : Kˣ) : K) *
          (fac v n * ifac v (e - n) * ifac v b) *
          (((v ^ (-(p.2 * (e + b + 2 - n)) : ℤ) : Kˣ) : K) *
            (fac v (b + p.2) * fac v (e - p.2) * (ifac v p.2 * ifac v (n - p.2)))) := by
      rintro ⟨i, j⟩ hij
      obtain rfl := mem_antidiagonal.1 hij
      simp only
      rw [rise_add_one hv (by push_cast at he ⊢; omega),
        show -((b : ℤ) + ((i + j : ℕ) : ℤ)) + i = -(b + j) by push_cast; ring,
        rise_neg hv (by omega), qBinomial_eq_fac hv, show (b : ℤ) + j - j = b by ring,
        show (e : ℤ) - ((i + j : ℕ) : ℤ) + i = e - j by push_cast; ring,
        show ((i + j : ℕ) : ℤ) - j = i by push_cast; ring, pow_add,
        show fac v ((i : ℤ) + j) = fac v ((i + j : ℕ) : ℤ) by rw [Nat.cast_add]]
      have e1 := val_zpow_add v (((i + j : ℕ) : ℤ) * (e + b + 2 - ((i + j : ℕ) : ℤ)))
        (-(j * (e + b + 2 - ((i + j : ℕ) : ℤ))))
      rw [show ((i + j : ℕ) : ℤ) * (e + b + 2 - ((i + j : ℕ) : ℤ)) +
        -(j * (e + b + 2 - ((i + j : ℕ) : ℤ))) = -(i * (-(b + ((i + j : ℕ) : ℤ)) -
          (e - ((i + j : ℕ) : ℤ) + 1) + ((i + j : ℕ) : ℤ) - 1)) by push_cast; ring] at e1
      rw [e1]
      ring
    rw [sum_congr rfl h1, ← mul_sum, show -((b : ℤ) + n) - (e - n + 1) = -(e + b + 1) by ring,
      rise_neg hv (by omega)] at h
    have e1 := fac_mul_ifac hv (show (0 : ℤ) ≤ e - n by omega)
    have e2 := fac_mul_ifac hv (Int.natCast_nonneg n)
    have e3 := fac_mul_ifac hv (Int.natCast_nonneg b)
    have e4 := val_zpow_mul_neg v (n * (e + b + 2 - n))
    have e5 := val_zpow_add v (n * (e - n + 1)) (-(n * (e + b + 2 - n)))
    rw [show (n : ℤ) * (e - n + 1) + -(n * (e + b + 2 - n)) = -(n * (b + 1)) by ring] at e5
    simp only [Prod.fst_swap]
    set S := ∑ p ∈ antidiagonal n, ((v ^ (-(p.2 * (e + b + 2 - n)) : ℤ) : Kˣ) : K) *
      (fac v (b + p.2) * fac v (e - p.2) * (ifac v p.2 * ifac v (n - p.2)))
    have h2 : (-1 : K) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 : (((v ^ (n * (e + b + 2 - n) : ℤ) : Kˣ) : K) *
        ((v ^ (-(n * (e + b + 2 - n)) : ℤ) : Kˣ) : K)) * (fac v n * ifac v n) *
        (fac v (e - n) * ifac v (e - n)) * (fac v b * ifac v b) * S =
        ((v ^ (n * (e - n + 1) : ℤ) : Kˣ) : K) * ((v ^ (-(n * (e + b + 2 - n)) : ℤ) : Kˣ) : K) *
        (fac v (e - n) * fac v b * fac v (e + b + 1) * (ifac v n * ifac v (e + b + 1 - n))) := by
      apply mul_left_cancel₀ h2
      linear_combination (((v ^ (-(n * (e + b + 2 - n)) : ℤ) : Kˣ) : K) * ifac v n *
        fac v (e - n) * fac v b) * h
    rw [e1, e2, e3, e4, ← e5] at h3
    simpa using h3
  · intro i hi
    rw [ifac_of_neg v (show (n : ℤ) - i < 0 by have := mem_Ico.1 hi; omega)]
    ring

/-- **The sum of Saalschütz** with three negative integers above. -/
theorem sum_fac_three {p : ℤ} {m n : ℕ} (hm : 0 ≤ p + m) (hn : 0 ≤ p + n) (x : ℕ) :
    ∑ k ∈ range (m + 1), fac v (p + m + n + x - k) * (ifac v k * ifac v (p + k) *
        ifac v (m - k) * ifac v (n - k) * ifac v (x - k)) =
      fac v (p + m + n) * fac v (p + m + x) * fac v (p + n + x) *
        (ifac v m * ifac v n * ifac v x * ifac v (p + m) * ifac v (p + n) * ifac v (p + x)) := by
  have h := sum_saalschutz v m (-n) (-x) (p + 1)
  rw [show p + 1 - -(n : ℤ) = p + n + 1 by ring, show p + 1 - -(x : ℤ) = p + x + 1 by ring,
    rise_add_one hv (by omega), rise_add_one hv (by omega)] at h
  have h1 : ∀ q ∈ antidiagonal m, (-1) ^ q.1 * qBinomial v (q.1 + q.2) q.1 * rise v (-n) q.1 *
        rise v (-x) q.1 * rise v (p + 1 + q.1) q.2 *
          rise v (-n + -x - (p + 1) - m + 1 + q.1) q.2 =
      (-1) ^ m * (fac v m * fac v n * fac v x * fac v (p + m) * ifac v (p + n + x)) *
        (fac v (p + m + n + x - q.1) * (ifac v q.1 * ifac v (p + q.1) *
          ifac v (m - q.1) * ifac v (n - q.1) * ifac v (x - q.1))) := by
    rintro ⟨i, j⟩ hij
    obtain rfl := mem_antidiagonal.1 hij
    simp only
    rw [show -(n : ℤ) + -x - (p + 1) - ((i + j : ℕ) : ℤ) + 1 + i =
        -(p + ((i + j : ℕ) : ℤ) + n + x - i) by ring, show p + 1 + (i : ℤ) = p + i + 1 by ring,
      rise_neg hv (by omega), rise_neg hv (by omega), rise_neg hv (by omega),
      rise_add_one hv (by omega), qBinomial_eq_fac hv,
      show p + ((i + j : ℕ) : ℤ) + n + x - i - j = p + n + x by push_cast; ring,
      show ((i + j : ℕ) : ℤ) - i = j by push_cast; ring,
      show p + (i : ℤ) + j = p + ((i + j : ℕ) : ℤ) by push_cast; ring, ← Nat.cast_add, pow_add]
    have hi : ((-1 : K) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    linear_combination (((-1) ^ i * (-1) ^ j) * fac v ((i + j : ℕ) : ℤ) * fac v n * fac v x *
      fac v (p + ((i + j : ℕ) : ℤ)) * ifac v (p + n + x) *
      (fac v (p + ((i + j : ℕ) : ℤ) + n + x - i) *
        (ifac v i * ifac v (p + i) * ifac v j * ifac v (n - i) * ifac v (x - i)))) * hi
  rw [sum_congr rfl h1, ← mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have e1 := fac_mul_ifac hv (show 0 ≤ p + n + x by omega)
  have e2 := fac_mul_ifac hv (Int.natCast_nonneg m)
  have e3 := fac_mul_ifac hv (Int.natCast_nonneg n)
  have e4 := fac_mul_ifac hv (Int.natCast_nonneg x)
  have e5 := fac_mul_ifac hv hm
  have hs : ((-1 : K) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  generalize (∑ k ∈ range (m + 1), fac v (p + m + n + x - k) * (ifac v k * ifac v (p + k) *
        ifac v (m - k) * ifac v (n - k) * ifac v (x - k))) = S at h ⊢
  have e6 : (-1 : K) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show p + (n : ℤ) + m = p + m + n by ring, show p + (x : ℤ) + m = p + m + x by ring] at h
  have h2 : (fac v m * ifac v m) * (fac v n * ifac v n) * (fac v x * ifac v x) *
      (fac v (p + m) * ifac v (p + m)) * (fac v (p + n + x) * ifac v (p + n + x)) * S =
      fac v (p + m + n) * fac v (p + m + x) * fac v (p + n + x) *
        (ifac v m * ifac v n * ifac v x * ifac v (p + m) * ifac v (p + n) * ifac v (p + x)) := by
    apply mul_left_cancel₀ e6
    linear_combination (ifac v m * ifac v n * ifac v x * ifac v (p + m) * fac v (p + n + x)) * h
  rw [e1, e2, e3, e4, e5] at h2
  simpa using h2

/-- **The sum of Saalschütz** with two negative integers above. -/
theorem sum_fac_two {g w : ℤ} {m n w' : ℕ} (hm : 0 ≤ g + m) (hn : 0 ≤ g + n)
    (hg : w = w' + 1 + g) :
    ∑ k ∈ range (m + 1), (-1) ^ k * (fac v (w' + k) * fac v (m + n + g - k) *
        (ifac v k * ifac v (m - k) * ifac v (n - k) * ifac v (w + k))) =
      fac v w' * fac v (w + m + n) * fac v (g + m) * fac v (g + n) *
        (ifac v m * ifac v n * ifac v (w + m) * ifac v (w + n) * ifac v g) := by
  have h := sum_saalschutz v m (-n) (w' + 1) (w + 1)
  rw [show w + 1 - -(n : ℤ) = w + n + 1 by ring, show w + 1 - ((w' : ℤ) + 1) = g + 1 by omega,
    rise_add_one hv (by omega), rise_add_one hv (by omega)] at h
  have h1 : ∀ q ∈ antidiagonal m, (-1) ^ q.1 * qBinomial v (q.1 + q.2) q.1 * rise v (-n) q.1 *
        rise v (w' + 1) q.1 * rise v (w + 1 + q.1) q.2 *
          rise v (-n + (w' + 1) - (w + 1) - m + 1 + q.1) q.2 =
      (-1) ^ m * (fac v m * fac v n * ifac v w' * fac v (w + m) * ifac v (g + n)) *
        ((-1) ^ q.1 * (fac v (w' + q.1) * fac v (m + n + g - q.1) * (ifac v q.1 *
          ifac v (m - q.1) * ifac v (n - q.1) * ifac v (w + q.1)))) := by
    rintro ⟨i, j⟩ hij
    obtain rfl := mem_antidiagonal.1 hij
    simp only
    rw [show -(n : ℤ) + (w' + 1) - (w + 1) - ((i + j : ℕ) : ℤ) + 1 + i =
        -(((i + j : ℕ) : ℤ) + n + g - i) by rw [hg]; ring, show w + 1 + (i : ℤ) = w + i + 1 by ring,
      rise_neg hv (by omega), rise_neg hv (by omega), rise_add_one hv (by omega),
      rise_add_one hv (by omega), qBinomial_eq_fac hv,
      show ((i + j : ℕ) : ℤ) + n + g - i - j = g + n by push_cast; ring,
      show ((i + j : ℕ) : ℤ) - i = j by push_cast; ring,
      show w + (i : ℤ) + j = w + ((i + j : ℕ) : ℤ) by push_cast; ring, ← Nat.cast_add, pow_add]
    ring
  rw [sum_congr rfl h1, ← mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have e1 := fac_mul_ifac hv hn
  have e2 := fac_mul_ifac hv (Int.natCast_nonneg m)
  have e3 := fac_mul_ifac hv (Int.natCast_nonneg n)
  have e4 := fac_mul_ifac hv (Int.natCast_nonneg w')
  have e5 := fac_mul_ifac hv (show 0 ≤ w + m by omega)
  generalize (∑ k ∈ range (m + 1), (-1) ^ k * (fac v (w' + k) * fac v (m + n + g - k) *
        (ifac v k * ifac v (m - k) * ifac v (n - k) * ifac v (w + k)))) = S at h ⊢
  have e6 : (-1 : K) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show w + (n : ℤ) + m = w + m + n by ring] at h
  have h2 : (fac v m * ifac v m) * (fac v n * ifac v n) * (fac v w' * ifac v w') *
      (fac v (w + m) * ifac v (w + m)) * (fac v (g + n) * ifac v (g + n)) * S =
      fac v w' * fac v (w + m + n) * fac v (g + m) * fac v (g + n) *
        (ifac v m * ifac v n * ifac v (w + m) * ifac v (w + n) * ifac v g) := by
    apply mul_left_cancel₀ e6
    linear_combination (ifac v m * ifac v n * fac v w' * ifac v (w + m) * fac v (g + n)) * h
  rw [e1, e2, e3, e4, e5] at h2
  simpa using h2

end FurtherTheory.QuantumSixJ
