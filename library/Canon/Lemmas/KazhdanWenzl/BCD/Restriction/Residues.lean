/-
Partial fractions of the generating functions of the first column.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Values
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FieldSimp

/-!
# Three simple poles

If the generating function at `[1 ^ n]` is a sum of three simple fractions, two of them at the
eigenvalues of the steps along the column, then its polynomial is determined by the three
residues. In particular it vanishes at a point where two of the three candidate poles meet, and
the eigenvalue of the third step is that of the box `(0, 1)` unless the value there vanishes.

* `TubaWenzl.Param.IsTriple`: the hypothesis.
* `TubaWenzl.Param.IsTriple.eq_colPoly`: the polynomial, when the third pole is at `q`.
* `TubaWenzl.Param.IsTriple.sum_eq`: the residues sum to the loop value.
-/

namespace TubaWenzl

namespace Param

open Filter Polynomial

variable {k : Type*} [Field k] [CharZero k] (P : Param k)

/-- The generating function at `[1 ^ n]` is the sum of the fractions with the residues `a`, `b`,
`c` at the step back, at the step down the column and at `v`. -/
def IsTriple (n : ℕ) (a b c v : k) : Prop :=
  ∀ᶠ u in cofinite, a / (u - P.down n) + b / (u - P.up n) + c / (u - v) = P.colGen n u

/-- The polynomial of the generating function at `[1 ^ n]`, as a polynomial. -/
noncomputable def colPolynomial (n : ℕ) : k[X] :=
  Polynomial.C (P.colPoly n 0) +
    Polynomial.C ((P.colPoly n 1 - P.colPoly n (-1)) / 2) * Polynomial.X +
    Polynomial.C P.d * Polynomial.X ^ 2

/-- The column polynomial takes the values of `colPoly`. -/
theorem eval_colPolynomial (n : ℕ) (u : k) : (P.colPolynomial n).eval u = P.colPoly n u := by
  simp only [colPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  simp only [colPoly]
  ring

/-- Polynomials with the same values at all but finitely many points are equal. -/
theorem eq_of_eventually_eval_eq {f g : k[X]}
    (h : ∀ᶠ u in cofinite, f.eval u = g.eval u) : f = g :=
  eq_of_infinite_eval_eq f g
    (Filter.frequently_cofinite_iff_infinite.1 h.frequently)

namespace IsTriple

variable {P} {n : ℕ} {a b c v : k}

/-- The identity of polynomials given by the three fractions. -/
theorem identity (h : P.IsTriple n a b c v) (u : k) :
    (a * (u - P.up n) * (u - v) + b * (u - P.down n) * (u - v) +
        c * (u - P.down n) * (u - P.up n)) * (u - P.q) = P.colPoly n u * (u - v) := by
  have e : (Polynomial.C a * (X - Polynomial.C (P.up n)) * (X - Polynomial.C v) +
        Polynomial.C b * (X - Polynomial.C (P.down n)) * (X - Polynomial.C v) +
        Polynomial.C c * (X - Polynomial.C (P.down n)) * (X - Polynomial.C (P.up n))) *
          (X - Polynomial.C (P.q : k)) = P.colPolynomial n * (X - Polynomial.C v) := by
    refine eq_of_eventually_eval_eq ?_
    filter_upwards [h, eventually_ne_cofinite (P.down n), eventually_ne_cofinite (P.up n),
      eventually_ne_cofinite v, eventually_ne_cofinite (P.q : k)] with x hx h1 h2 h3 h4
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_colPolynomial]
    rw [colGen] at hx
    field_simp at hx
    linear_combination hx
  have e' := congrArg (Polynomial.eval u) e
  simpa only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_colPolynomial] using e'

/-- The polynomial, when the third pole is at the eigenvalue of the box `(0, 1)`. -/
theorem eq_colPoly (h : P.IsTriple n a b c P.q) (u : k) :
    a * (u - P.up n) * (u - P.q) + b * (u - P.down n) * (u - P.q) +
        c * (u - P.down n) * (u - P.up n) = P.colPoly n u := by
  have e : Polynomial.C a * (X - Polynomial.C (P.up n)) * (X - Polynomial.C (P.q : k)) +
      Polynomial.C b * (X - Polynomial.C (P.down n)) * (X - Polynomial.C (P.q : k)) +
      Polynomial.C c * (X - Polynomial.C (P.down n)) * (X - Polynomial.C (P.up n)) =
      P.colPolynomial n := by
    refine eq_of_eventually_eval_eq ?_
    filter_upwards [eventually_ne_cofinite (P.q : k)] with x h4
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_colPolynomial]
    exact mul_right_cancel₀ h4 (h.identity x)
  have e' := congrArg (Polynomial.eval u) e
  simpa only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_colPolynomial] using e'

omit [CharZero k] in
/-- A vanishing residue may sit anywhere. -/
theorem change_val (h : P.IsTriple n a b c v) (hc : c = 0) (w : k) : P.IsTriple n a b c w := by
  filter_upwards [h] with x hx
  simpa [hc] using hx

omit [CharZero k] in
/-- A third pole at the step down the column merges with it. -/
theorem merge_up (h : P.IsTriple n a b c v) (hv : v = P.up n) :
    P.IsTriple n a (b + c) 0 P.q := by
  filter_upwards [h] with x hx
  rw [← hx, hv, zero_div, add_zero, add_div]
  ring

/-- The residues sum to the loop value. -/
theorem sum_eq (h : P.IsTriple n a b c v) : a + b + c = P.d := by
  have e1 := h.identity (1 : k)
  have e2 := h.identity (2 : k)
  have e0 := h.identity (0 : k)
  have em := h.identity (-1 : k)
  have p2 : P.colPoly n 2 = 3 * P.colPoly n 1 - 3 * P.colPoly n 0 + P.colPoly n (-1) := by
    simp only [colPoly]
    ring
  have q2 := P.colPoly_second_difference n
  rw [p2] at e2
  apply mul_left_cancel₀ (show (6 : k) ≠ 0 by norm_num)
  linear_combination e2 - 3 * e1 + 3 * e0 - em + 3 * q2

/-- Where the poles at `q` and at the step back meet, the polynomial vanishes. -/
theorem colPoly_side_eq_zero_of_eq_down (h : P.IsTriple n a b c v)
    (he : (P.q : k) = P.down n) : P.colPoly n P.q = 0 := by
  rcases eq_or_ne (P.q : k) v with hv | hv
  · rw [← hv] at h
    rw [← h.eq_colPoly, ← he]
    ring
  · have e := h.identity P.q
    rw [sub_self, mul_zero, eq_comm, mul_eq_zero] at e
    exact e.resolve_right (sub_ne_zero.2 hv)

/-- Where the poles at `q` and at the step down the column meet, the polynomial vanishes. -/
theorem colPoly_side_eq_zero_of_eq_up (h : P.IsTriple n a b c v)
    (he : (P.q : k) = P.up n) : P.colPoly n P.q = 0 := by
  rcases eq_or_ne (P.q : k) v with hv | hv
  · rw [← hv] at h
    rw [← h.eq_colPoly, ← he]
    ring
  · have e := h.identity P.q
    rw [sub_self, mul_zero, eq_comm, mul_eq_zero] at e
    exact e.resolve_right (sub_ne_zero.2 hv)

/-- Where the poles at the two steps along the column meet, the polynomial vanishes. -/
theorem colPoly_up_eq_zero_of_eq_down (h : P.IsTriple n a b c v)
    (he : P.up n = P.down n) : P.colPoly n (P.up n) = 0 := by
  rcases eq_or_ne (P.up n) v with hv | hv
  · rw [← (h.merge_up hv.symm).eq_colPoly, ← he]
    ring
  · have e := h.identity (P.up n)
    rw [sub_self, he, sub_self, ← he] at e
    simp only [mul_zero, zero_mul, add_zero, eq_comm (a := (0 : k)), mul_eq_zero] at e
    exact e.resolve_right (sub_ne_zero.2 hv)

/-- A nonzero value at `q`, away from the other poles, forces the third pole to be there. -/
theorem val_eq (h : P.IsTriple n a b c v) (hne : P.colPoly n P.q ≠ 0) : v = P.q := by
  have e := h.identity P.q
  rw [sub_self, mul_zero, eq_comm, mul_eq_zero] at e
  exact (sub_eq_zero.1 (e.resolve_left hne)).symm

/-- The third pole, if its residue is not zero, is one of the three candidates. -/
theorem val_mem (h : P.IsTriple n a b c v) (hc : c ≠ 0) :
    v = P.down n ∨ v = P.up n ∨ v = P.q := by
  have e := h.identity v
  simpa [sub_self, hc, mul_eq_zero, sub_eq_zero, or_assoc] using e

end IsTriple

end Param

end TubaWenzl
