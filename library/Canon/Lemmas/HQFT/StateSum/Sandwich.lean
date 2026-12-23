/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Matrix.Mul

/-!
# Matrices that agree between powers of collar matrices

Let `C` be the collar matrix of a base.  The values of two fillings of one cobordism agree after
multiplication by the squares of the collar matrices on both sides.  Since a collar and a double
collar fill the same cylinder, `C ^ 5 = C ^ 6`, so `C ^ 5` is idempotent, and the values
sandwiched between these idempotents depend only on the cobordism.
-/

open Matrix

namespace HQFT.StateSum

section Monoid

variable {M : Type*} [Monoid M] {c : M}

/-- A collar that agrees with its square between two squares has its fifth and sixth powers
equal. -/
theorem pow_five_eq_pow_six (h : c ^ 2 * c * c ^ 2 = c ^ 2 * c ^ 2 * c ^ 2) : c ^ 5 = c ^ 6 := by
  simpa [← pow_add, ← pow_succ] using h

/-- When the fifth and sixth powers agree, so do all higher ones. -/
theorem pow_five_add (h : c ^ 5 = c ^ 6) (j : ℕ) : c ^ (5 + j) = c ^ 5 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, pow_succ, ih, ← pow_succ, ← h]

/-- The fifth power is then idempotent. -/
theorem pow_five_mul_pow_five (h : c ^ 5 = c ^ 6) : c ^ 5 * c ^ 5 = c ^ 5 := by
  rw [← pow_add, pow_five_add h]

end Monoid

section Matrix

variable {K : Type*} [CommRing K] {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b]
  [DecidableEq b] [Fintype c] [DecidableEq c]

/-- Matrices that agree between squares of the collars agree between fifth powers. -/
theorem sandwich_five {A : Matrix a a K} {B : Matrix b b K} {Z Z' : Matrix a b K}
    (h : A ^ 2 * Z * B ^ 2 = A ^ 2 * Z' * B ^ 2) : A ^ 5 * Z * B ^ 5 = A ^ 5 * Z' * B ^ 5 := by
  have key : ∀ Y : Matrix a b K, A ^ 5 * Y * B ^ 5 = A ^ 3 * (A ^ 2 * Y * B ^ 2) * B ^ 3 := by
    intro Y
    rw [show A ^ 5 = A ^ 3 * A ^ 2 from pow_add A 3 2, show B ^ 5 = B ^ 2 * B ^ 3 from
      pow_add B 2 3]
    simp only [Matrix.mul_assoc]
  rw [key, key, h]

end Matrix

end HQFT.StateSum
