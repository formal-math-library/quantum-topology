/-
Twist regions in a Temperley–Lieb algebra: the powers of a combination of `1` and a generator.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Twist regions are polynomial in a power of the variable

Let `e` be an element of an algebra over a field with `e * e = δ • e`, `δ ≠ 0`, as a generator
of a Temperley–Lieb algebra with loop value `δ`.  Then `p = δ⁻¹ • e` and `q = 1 - p` are
complementary idempotents and every combination `x • 1 + y • e` is `x • q + (x + y * δ) • p`,
so its powers are `x ^ n • q + (x + y * δ) ^ n • p`.

A twist region of a braid word is such a power: for the loop value `δ = -z - z⁻¹` the letter
`1 + z e` has the eigenvalues `1` on `q` and `-z²` on `p`, so that `2 n` of them are
`q + (z⁴) ^ n p`, a polynomial of degree one in `(z⁴) ^ n` whose coefficients are the two
idempotents.

## Main statements

* `JonesDichotomy.isIdempotentElem_inv_smul`: `δ⁻¹ • e` is an idempotent.
* `JonesDichotomy.smul_one_add_smul_eq`, `JonesDichotomy.smul_one_add_smul_pow`: a combination
  of `1` and `e` and its powers in terms of the two idempotents.
-/

namespace JonesDichotomy

variable {K : Type*} [Field K] {B : Type*} [Ring B] [Algebra K B] {e : B} {δ : K}

/-- If `e * e = δ • e` with `δ ≠ 0`, then `δ⁻¹ • e` is an idempotent. -/
theorem isIdempotentElem_inv_smul (hδ : δ ≠ 0) (he : e * e = δ • e) :
    IsIdempotentElem (δ⁻¹ • e) := by
  unfold IsIdempotentElem
  rw [smul_mul_smul_comm, he, smul_smul, mul_assoc, inv_mul_cancel₀ hδ, mul_one]

/-- A combination of `1` and `e` in terms of `δ⁻¹ • e` and its complement: the coefficient of
the complement is `x`, that of `δ⁻¹ • e` is `x + y * δ`. -/
theorem smul_one_add_smul_eq (hδ : δ ≠ 0) (x y : K) :
    x • (1 : B) + y • e = x • (1 - δ⁻¹ • e) + (x + y * δ) • (δ⁻¹ • e) := by
  match_scalars
  · ring
  · field_simp
    ring

/-- **The powers of a combination of `1` and a Temperley–Lieb generator.**  If `e * e = δ • e`
with `δ ≠ 0`, then `x • 1 + y • e` has the eigenvalue `x` on the idempotent `1 - δ⁻¹ • e` and
the eigenvalue `x + y * δ` on the idempotent `δ⁻¹ • e`, and so have its powers. -/
theorem smul_one_add_smul_pow (hδ : δ ≠ 0) (he : e * e = δ • e) (x y : K) (n : ℕ) :
    (x • (1 : B) + y • e) ^ n = x ^ n • (1 - δ⁻¹ • e) + (x + y * δ) ^ n • (δ⁻¹ • e) := by
  have hp : (δ⁻¹ • e) * (δ⁻¹ • e) = δ⁻¹ • e := (isIdempotentElem_inv_smul hδ he).eq
  rw [smul_one_add_smul_eq hδ]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 - δ⁻¹ • e) * (1 - δ⁻¹ • e) = 1 - δ⁻¹ • e := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hp, sub_self, sub_zero]
    have h2 : (1 - δ⁻¹ • e) * (δ⁻¹ • e) = 0 := by
      rw [sub_mul, one_mul, hp, sub_self]
    have h3 : (δ⁻¹ • e) * (1 - δ⁻¹ • e) = 0 := by
      rw [mul_sub, mul_one, hp, sub_self]
    rw [pow_succ, ih, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, h3, hp, smul_zero, smul_zero, add_zero,
      zero_add, pow_succ, pow_succ]

end JonesDichotomy
