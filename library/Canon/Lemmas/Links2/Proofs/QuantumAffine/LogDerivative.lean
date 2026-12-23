import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Logarithmic derivatives of series and shifts of currents

A series with invertible constant term and coefficients in any algebra has a logarithmic derivative.
If the series exchanges with a current by a scalar `Q`, the coefficients of its logarithmic
derivative shift the current by the coefficients `Q ^ n - Q ^ (-n)`.
-/

open Finset

namespace Published2.Links.SlTwoRelations

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

section Exchange

variable {S a : ℕ → A} {X : ℤ → A} {Q : K} (h0 : ∀ l, S 0 * X l = Q • (X l * S 0))
  (h : ∀ n l, S (n + 1) * X l - Q • (S n * X (l + 1)) = Q • (X l * S (n + 1)) - X (l + 1) * S n)
include h0 h

/-- A series that exchanges with a current, moved past it. -/
theorem exchange_eq_sum (n : ℕ) (l : ℤ) : Q • (S n * X l) - X l * S n =
    ∑ m ∈ range (n + 1), ((Q ^ 2 - 1) * Q ^ m) • (X (l + m) * S (n - m)) := by
  induction n generalizing l with
  | zero =>
    simp only [zero_add, sum_range_one, pow_zero, Nat.cast_zero, add_zero, Nat.sub_zero, h0]
    module
  | succ n ih =>
    have h1 : ∑ m ∈ range (n + 1), ((Q ^ 2 - 1) * Q ^ (m + 1)) •
        (X (l + ((m + 1 : ℕ) : ℤ)) * S (n + 1 - (m + 1))) =
          Q • (Q • (S n * X (l + 1)) - X (l + 1) * S n) := by
      rw [ih, smul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [smul_smul, Nat.add_sub_add_right, Nat.cast_succ, add_assoc l, add_comm (1 : ℤ)]
      congr 1
      ring
    rw [sum_range_succ', h1]
    simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, Nat.sub_zero]
    have h2 := congrArg (Q • ·) (h n l)
    linear_combination (norm := module) h2

/-- The logarithmic derivative of a series that exchanges with a current shifts the current. -/
theorem commutator_of_exchange (hQ : Q ≠ 0) (hS : IsUnit (S 0))
    (ha : ∀ n : ℕ, (n : K) • S n = ∑ m ∈ range n, a m * S (n - 1 - m)) (n : ℕ) (l : ℤ) :
    a n * X l - X l * a n = (Q ^ (n + 1) - (Q ^ (n + 1))⁻¹) • X (l + (n + 1 : ℕ)) := by
  set D : ℕ → ℤ → A := fun n l => ∑ m ∈ range n, (a m * X l - X l * a m) * S (n - 1 - m) with hD
  set G : ℕ → ℤ → A := fun n l => ∑ m ∈ range n,
    (Q ^ (m + 1) - (Q ^ (m + 1))⁻¹) • (X (l + (m + 1 : ℕ)) * S (n - 1 - m)) with hG
  have hDr : ∀ n l, Q • D (n + 1) l - D n (l + 1) = Q • (S n * X (l + 1)) - X (l + 1) * S n := by
    intro n l
    have e1 : Q • ∑ m ∈ range (n + 1), a m * X l * S (n - m) -
        ∑ m ∈ range n, a m * X (l + 1) * S (n - 1 - m) =
          ((n + 1 : ℕ) : K) • (S (n + 1) * X l) - (Q * n) • (S n * X (l + 1)) := by
      rw [← smul_mul_assoc, ha, mul_smul, ← smul_mul_assoc (n : K), ha, sum_mul, sum_mul,
        smul_sum, smul_sum, sum_range_succ, sum_range_succ, add_sub_right_comm, ← sum_sub_distrib,
        add_sub_right_comm, ← sum_sub_distrib]
      congr 1
      · refine sum_congr rfl fun m hm => ?_
        obtain ⟨j, hj⟩ : ∃ j, n - m = j + 1 := ⟨n - m - 1, by have := mem_range.1 hm; omega⟩
        have h1 := congrArg (a m * ·) (h j l)
        simp only [mul_sub, mul_smul_comm, ← mul_assoc] at h1
        rw [Nat.add_sub_cancel, hj, show n - 1 - m = j by omega]
        linear_combination (norm := module) -h1
      · rw [Nat.add_sub_cancel, Nat.sub_self, mul_assoc, mul_assoc, h0, mul_smul_comm]
    have e2 : ∀ n l, X l * ∑ m ∈ range n, a m * S (n - 1 - m) = (n : K) • (X l * S n) :=
      fun n l => by rw [← ha, mul_smul_comm]
    have e3 : ∀ n l, D n l = ∑ m ∈ range n, a m * X l * S (n - 1 - m) - (n : K) • (X l * S n) :=
      fun n l => by
        rw [← e2, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun m _ => by rw [sub_mul, ← mul_assoc]
    have h2 := congrArg ((n + 1 : K) • ·) (h n l)
    rw [e3, e3]
    simp only [Nat.add_sub_cancel] at *
    push_cast at *
    linear_combination (norm := module) e1 + h2
  have hGr : ∀ n l, Q • G (n + 1) l - G n (l + 1) = Q • (S n * X (l + 1)) - X (l + 1) * S n := by
    intro n l
    have e1 : G n (l + 1) = ∑ m ∈ range (n + 1),
        (Q ^ m - (Q ^ m)⁻¹) • (X (l + (m + 1 : ℕ)) * S (n - m)) := by
      rw [sum_range_succ', pow_zero, inv_one, sub_self, zero_smul, add_zero]
      refine sum_congr rfl fun m _ => ?_
      rw [show l + 1 + ((m + 1 : ℕ) : ℤ) = l + ((m + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        show n - 1 - m = n - (m + 1) by omega]
    rw [e1, exchange_eq_sum h0 h, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [smul_smul, Nat.add_sub_cancel, ← sub_smul, Nat.cast_succ, add_assoc l, add_comm (1 : ℤ)]
    congr 1
    field_simp
    ring
  have key : ∀ n l, D n l = G n l := by
    intro n
    induction n with
    | zero => intro l; simp [hD, hG]
    | succ n ih =>
      intro l
      refine smul_right_injective A hQ ?_
      have h1 := hDr n l
      rw [← hGr n l, ih] at h1
      exact sub_left_injective h1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := key (n + 1) l
    simp only [hD, hG, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self] at h1
    rw [sum_congr rfl fun m hm => by rw [ih m (mem_range.1 hm), smul_mul_assoc], add_right_inj,
      ← smul_mul_assoc] at h1
    exact hS.mul_right_cancel h1

end Exchange

section Logarithm

variable {S a : ℕ → A} (hS : IsUnit (S 0))
include hS

/-- A series with invertible constant term has a logarithmic derivative. -/
theorem exists_logDeriv : ∃ a : ℕ → A, ∀ n : ℕ, (n : K) • S n =
    ∑ m ∈ range n, a m * S (n - 1 - m) := by
  obtain ⟨u, hu⟩ := hS
  set F : PowerSeries A := PowerSeries.mk S
  set E : PowerSeries A := PowerSeries.mk fun n => (n : K) • S n
  set G := E * PowerSeries.invOfUnit F u
  have hF : PowerSeries.constantCoeff F = u := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hu]
  have hG : G * F = E := by rw [mul_assoc, PowerSeries.invOfUnit_mul F u hF, mul_one]
  have h0 : PowerSeries.coeff 0 G = 0 := by simp [G, E, PowerSeries.coeff_mul]
  refine ⟨fun m => PowerSeries.coeff (m + 1) G, fun n => ?_⟩
  have h := congrArg (PowerSeries.coeff n) hG
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', h0,
    zero_mul, add_zero, PowerSeries.coeff_mk] at h
  rw [← h]
  refine sum_congr rfl fun m _ => ?_
  rw [PowerSeries.coeff_mk, show n - (m + 1) = n - 1 - m by omega]

variable (ha : ∀ n : ℕ, (n : K) • S n = ∑ m ∈ range n, a m * S (n - 1 - m))
include ha

/-- What commutes with the coefficients of a series commutes with those of its logarithmic
derivative. -/
theorem commute_logDeriv {y : A} (hy : ∀ n, Commute y (S n)) (n : ℕ) : Commute y (a n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := ha (n + 1)
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, ← sub_eq_iff_eq_add'] at h
    have h1 : Commute y (a n * S 0) := h ▸ ((hy _).smul_right _).sub_right
      (Commute.sum_right _ _ _ fun m hm => (ih m (mem_range.1 hm)).mul_right (hy _))
    refine hS.mul_right_cancel ?_
    rw [mul_assoc, h1.eq, mul_assoc, mul_assoc, (hy 0).eq]

/-- The logarithmic derivative is unique. -/
theorem logDeriv_unique {b : ℕ → A}
    (hb : ∀ n : ℕ, (n : K) • S n = ∑ m ∈ range n, b m * S (n - 1 - m)) (n : ℕ) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := (ha (n + 1)).symm.trans (hb (n + 1))
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun m hm => by rw [ih m (mem_range.1 hm)],
      add_right_inj, Nat.add_sub_cancel, Nat.sub_self] at h
    exact hS.mul_right_cancel h

end Logarithm

end Published2.Links.SlTwoRelations
