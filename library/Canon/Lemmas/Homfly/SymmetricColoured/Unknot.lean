/-
The recurrence of the symmetric-coloured invariant of the unknot.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.QProperShifted
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# The recurrence of the symmetric-coloured invariant of the unknot

The unreduced invariant of the unknot coloured by the `n`-th symmetric power is
`P n = ∏ i = 1..n, (a q ^ (i - 1) - a⁻¹ q ^ (1 - i)) / (q ^ i - q ^ (-i))`.  For `a` and `q`
independent it satisfies `(q x - q⁻¹) P (n + 1) = (a x - a⁻¹) P n` at `x = q ^ (2 n)`; no nonzero
polynomial annihilates it, and every annihilating pair of polynomials is proportional to this
one.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.unknotValue_recurrence`, `Homfly.SymColour.unknot_order_zero`;
* `Homfly.SymColour.unknot_first_order`.
-/

noncomputable section

open Finset QHolonomic Polynomial

namespace Homfly.SymColour

variable {K : Type*} [Field K]

/-- The product of the unknot. -/
def unknotValue (a q : Kˣ) (n : ℕ) : K :=
  ∏ i ∈ range n, shiftBrc a q i / brc q ((i : ℤ) + 1)

/-- The denominators do not vanish. -/
theorem brc_natCast_succ_ne_zero {a q : Kˣ}
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * q ^ j ≠ 1) (n : ℕ) :
    brc q ((n : ℤ) + 1) ≠ 0 := by
  have := brc_ne_zero q (zpow_ne_one_of_independent h) one_ne_zero (n := (n : ℤ) + 1) (by omega)
  simpa using this

/-- The value of the unknot does not vanish. -/
theorem unknotValue_ne_zero {a q : Kˣ} (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * q ^ j ≠ 1)
    (n : ℕ) : unknotValue a q n ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ =>
    div_ne_zero (shiftBrc_ne_zero h i) (brc_natCast_succ_ne_zero h i)

/-- The coefficient of the shift in the recurrence of the unknot. -/
def unknotLead (q : Kˣ) : K[X] := C (q : K) * X - C (q : K)⁻¹

/-- The coefficient without shift in the recurrence of the unknot. -/
def unknotConst (a : Kˣ) : K[X] := C (a : K) * X - C (a : K)⁻¹

/-- `(b x - b⁻¹)` at `x = q ^ (2 n)` is `q ^ n` times the bracket of `b q ^ n`. -/
theorem eval_linear_qsq (b q : Kˣ) (n : ℕ) :
    (C (b : K) * X - C (b : K)⁻¹).eval ((q : K) ^ (2 * n)) = (q : K) ^ n * shiftBrc b q n := by
  simp only [eval_sub, eval_mul, eval_C, eval_X, shiftBrc_eq, zpow_neg, zpow_natCast]
  have := q.ne_zero
  field_simp
  ring

/-- **The recurrence of the unknot.** -/
theorem unknotValue_recurrence {a q : Kˣ}
    (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * q ^ j ≠ 1) (n : ℕ) :
    (unknotLead q).eval ((q : K) ^ (2 * n)) * unknotValue a q (n + 1) =
      (unknotConst a).eval ((q : K) ^ (2 * n)) * unknotValue a q n := by
  rw [unknotLead, unknotConst, eval_linear_qsq, eval_linear_qsq, unknotValue, unknotValue,
    prod_range_succ]
  have h1 : shiftBrc q q n = brc q ((n : ℤ) + 1) := by
    simp [shiftBrc, brc, zpow_add, mul_comm]
  have h2 := brc_natCast_succ_ne_zero h n
  rw [h1]
  field_simp

/-- A polynomial that vanishes at all `q ^ (2 n)` is zero. -/
theorem eq_zero_of_eval_qsq {q : Kˣ} (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) {p : K[X]}
    (hp : ∀ n : ℕ, p.eval ((q : K) ^ (2 * n)) = 0) : p = 0 := by
  refine eq_zero_of_infinite_isRoot p
    (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (q : K) ^ (2 * n)) ?_ hp)
  intro m n hmn
  by_contra hne
  refine hq (2 * (m : ℤ) - 2 * n) (by omega) ?_
  have h1 : q ^ (2 * m) = q ^ (2 * n) := Units.ext (by simpa using hmn)
  rw [zpow_sub, ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast, zpow_natCast, h1,
    mul_inv_cancel]

/-- **No nonzero polynomial annihilates the unknot.** -/
theorem unknot_order_zero {a q : Kˣ} (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * q ^ j ≠ 1)
    {p : K[X]} (hp : ∀ n : ℕ, p.eval ((q : K) ^ (2 * n)) * unknotValue a q n = 0) : p = 0 :=
  eq_zero_of_eval_qsq (zpow_ne_one_of_independent h) fun n =>
    (mul_eq_zero.1 (hp n)).resolve_right (unknotValue_ne_zero h n)

/-- **Every annihilating pair of polynomials is proportional to the recurrence.** -/
theorem unknot_first_order {a q : Kˣ} (h : ∀ i j : ℤ, i ≠ 0 ∨ j ≠ 0 → a ^ i * q ^ j ≠ 1)
    {c₀ c₁ : K[X]}
    (hc : ∀ n : ℕ, c₀.eval ((q : K) ^ (2 * n)) * unknotValue a q n +
      c₁.eval ((q : K) ^ (2 * n)) * unknotValue a q (n + 1) = 0) :
    c₀ * unknotLead q + c₁ * unknotConst a = 0 := by
  refine unknot_order_zero h fun n => ?_
  have h1 := unknotValue_recurrence h n
  have h2 := hc n
  rw [eval_add, eval_mul, eval_mul]
  linear_combination (unknotLead q).eval ((q : K) ^ (2 * n)) * h2 -
    c₁.eval ((q : K) ^ (2 * n)) * h1

end Homfly.SymColour

end
