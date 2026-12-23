import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Lemmas.MelvinMorton.StateSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-!
# Sums over Gaussian binomial coefficients

Identities for sums `∑ u, [n; u] F(u)` in a commutative ring. They all follow by induction from the
Pascal rule in the form `sum_gaussBinom_succ`.
-/

open Finset MelvinMorton

namespace FurtherTheorems.KnotsQuivers

variable {R : Type*} [CommRing R] (p : R)

/-- Gaussian binomial coefficients vanish above the diagonal. -/
theorem gaussBinom_eq_zero {n u : ℕ} (h : n < u) : gaussBinom p n u = 0 := by
  induction n generalizing u with
  | zero => obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0); rfl
  | succ n ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    rw [gaussBinom, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- The Pascal rule for sums over Gaussian binomial coefficients. -/
theorem sum_gaussBinom_succ (n : ℕ) (F : ℕ → R) :
    ∑ u ∈ range (n + 2), gaussBinom p (n + 1) u * F u =
      ∑ u ∈ range (n + 1), gaussBinom p n u * (p ^ u * F u + F (u + 1)) := by
  have h0 : ∀ n, gaussBinom p n 0 = 1 := fun n => by cases n <;> rfl
  have h1 : ∑ u ∈ range (n + 1), gaussBinom p n u * (p ^ u * F u) =
      ∑ u ∈ range (n + 1), p ^ (u + 1) * gaussBinom p n (u + 1) * F (u + 1) + F 0 := by
    have h2 := sum_range_succ (fun u => gaussBinom p n u * (p ^ u * F u)) (n + 1)
    rw [gaussBinom_eq_zero p n.lt_succ_self, zero_mul, add_zero] at h2
    rw [← h2, sum_range_succ', h0, pow_zero, one_mul, one_mul]
    exact congrArg (· + F 0) (sum_congr rfl fun u _ => by ring)
  simp only [mul_add, sum_add_distrib]
  rw [h1, sum_range_succ', h0, one_mul, add_right_comm, ← sum_add_distrib]
  exact congrArg (· + F 0) (sum_congr rfl fun u _ => by rw [gaussBinom]; ring)

/-- The first factor of a q-Pochhammer symbol. -/
theorem qPochhammer_succ_left (x : R) (n : ℕ) :
    Ring.qPochhammer x p (n + 1) = (1 - x) * Ring.qPochhammer (p * x) p n := by
  rw [Ring.qPochhammer, prod_range_succ', pow_zero, mul_one, mul_comm, Ring.qPochhammer]
  exact congrArg _ (prod_congr rfl fun j _ => by rw [pow_succ]; ring)

/-- The q-binomial theorem. -/
theorem sum_gaussBinom_choose (n : ℕ) (x : R) :
    ∑ u ∈ range (n + 1), gaussBinom p n u * ((-1) ^ u * p ^ u.choose 2 * x ^ u) =
      Ring.qPochhammer x p n := by
  induction n generalizing x with
  | zero => simp [gaussBinom, Ring.qPochhammer]
  | succ n ih =>
    rw [sum_gaussBinom_succ, qPochhammer_succ_left, ← ih, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- `∑ [n; u] y ^ (n - u) (y; p)_u = 1`. -/
theorem sum_gaussBinom_pow_mul (n : ℕ) (y : R) :
    ∑ u ∈ range (n + 1), gaussBinom p n u * (y ^ (n - u) * Ring.qPochhammer y p u) = 1 := by
  induction n with
  | zero => simp [gaussBinom, Ring.qPochhammer]
  | succ n ih =>
    rw [sum_gaussBinom_succ, ← ih]
    refine sum_congr rfl fun u hu => ?_
    rw [show n + 1 - u = n - u + 1 by have := mem_range.1 hu; omega, Nat.add_sub_add_right,
      show Ring.qPochhammer y p (u + 1) = Ring.qPochhammer y p u * (1 - y * p ^ u) from
        prod_range_succ _ _]
    ring

/-- `∑ [n; u] ∏_{l < u} (x - p ^ l) = x ^ n`. -/
theorem sum_gaussBinom_prod_sub (n : ℕ) (x : R) :
    ∑ u ∈ range (n + 1), gaussBinom p n u * ∏ l ∈ range u, (x - p ^ l) = x ^ n := by
  induction n with
  | zero => simp [gaussBinom]
  | succ n ih =>
    rw [sum_gaussBinom_succ, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_range_succ]
    ring

/-- `∑ [n; u] (x y) ^ u (y; p)_(n - u) = ∑ [n; u] y ^ u ∏_{l < u} (x - p ^ l)`. -/
theorem sum_gaussBinom_mul_pow (n : ℕ) (x y : R) :
    ∑ u ∈ range (n + 1), gaussBinom p n u * ((x * y) ^ u * Ring.qPochhammer y p (n - u)) =
      ∑ u ∈ range (n + 1), gaussBinom p n u * (y ^ u * ∏ l ∈ range u, (x - p ^ l)) := by
  induction n generalizing y with
  | zero => simp [gaussBinom, Ring.qPochhammer]
  | succ n ih =>
    have h : ∑ u ∈ range (n + 1), gaussBinom p n u * (p ^ u * ((x * y) ^ u *
        Ring.qPochhammer y p (n + 1 - u)) + (x * y) ^ (u + 1) *
          Ring.qPochhammer y p (n + 1 - (u + 1))) =
        (1 - y) * ∑ u ∈ range (n + 1), gaussBinom p n u * ((x * (p * y)) ^ u *
          Ring.qPochhammer (p * y) p (n - u)) +
        x * y * ∑ u ∈ range (n + 1), gaussBinom p n u * ((x * y) ^ u *
          Ring.qPochhammer y p (n - u)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u hu => ?_
      rw [show n + 1 - u = n - u + 1 by have := mem_range.1 hu; omega, Nat.add_sub_add_right,
        qPochhammer_succ_left]
      ring
    rw [sum_gaussBinom_succ, sum_gaussBinom_succ, h, ih, ih, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_range_succ]
    ring

/-- `∑ [n; u] (-1) ^ u p ^ (u choose 2) x ^ u (y; p)_u` in powers of `x y`. -/
theorem sum_gaussBinom_choose_mul (n : ℕ) (x y : R) :
    ∑ u ∈ range (n + 1), gaussBinom p n u *
        ((-1) ^ u * p ^ u.choose 2 * x ^ u * Ring.qPochhammer y p u) =
      ∑ u ∈ range (n + 1), gaussBinom p n u *
        (p ^ (2 * u.choose 2) * (x * y) ^ u * Ring.qPochhammer (x * p ^ u) p (n - u)) := by
  induction n generalizing x y with
  | zero => simp [gaussBinom, Ring.qPochhammer]
  | succ n ih =>
    have h : ∑ u ∈ range (n + 1), gaussBinom p n u * (p ^ u *
        ((-1) ^ u * p ^ u.choose 2 * x ^ u * Ring.qPochhammer y p u) +
          (-1) ^ (u + 1) * p ^ (u + 1).choose 2 * x ^ (u + 1) * Ring.qPochhammer y p (u + 1)) =
        ∑ u ∈ range (n + 1), gaussBinom p n u *
          ((-1) ^ u * p ^ u.choose 2 * (p * x) ^ u * Ring.qPochhammer y p u) -
        x * (1 - y) * ∑ u ∈ range (n + 1), gaussBinom p n u *
          ((-1) ^ u * p ^ u.choose 2 * (p * x) ^ u * Ring.qPochhammer (p * y) p u) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [qPochhammer_succ_left, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [sum_gaussBinom_succ, sum_gaussBinom_succ, h, ih, ih, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [show n + 1 - u = n - u + 1 by have := mem_range.1 hu; omega, Nat.add_sub_add_right,
      qPochhammer_succ_left, Nat.choose_succ_succ, Nat.choose_one_right,
      show p * (x * p ^ u) = x * p ^ (u + 1) by ring, show p * x * p ^ u = x * p ^ (u + 1) by ring]
    ring

/-- A q-Chu–Vandermonde sum. -/
theorem sum_gaussBinom_vandermonde (n : ℕ) (x y : R) :
    ∑ u ∈ range (n + 1), gaussBinom p n u * (p ^ u.choose 2 * y ^ u *
        (∏ l ∈ range u, (p ^ l - x)) * Ring.qPochhammer (y * p ^ u) p (n - u)) =
      Ring.qPochhammer (x * y) p n := by
  induction n generalizing y with
  | zero => simp [gaussBinom, Ring.qPochhammer]
  | succ n ih =>
    rw [sum_gaussBinom_succ, qPochhammer_succ_left, show p * (x * y) = x * (p * y) by ring, ← ih,
      mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [show n + 1 - u = n - u + 1 by have := mem_range.1 hu; omega, Nat.add_sub_add_right,
      qPochhammer_succ_left, prod_range_succ, Nat.choose_succ_succ, Nat.choose_one_right,
      show p * (y * p ^ u) = y * p ^ (u + 1) by ring, show p * y * p ^ u = y * p ^ (u + 1) by ring]
    ring

end FurtherTheorems.KnotsQuivers
