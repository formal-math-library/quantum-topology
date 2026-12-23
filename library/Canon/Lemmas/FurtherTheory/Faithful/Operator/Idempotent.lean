/-
Traces of derivatives of idempotent matrices.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# Traces of derivatives of idempotent matrices

The derivatives of an idempotent matrix `P` are matrices `X` with `P * X + X * P = X`.  The trace of
the product of three of them is zero, so the two-form `tr (P dP dP)` is closed; its variation is the
derivative of the one-form `tr ((P P' - P' P) dP)`.

## Main results

* `FurtherTheory.Faithful.trace_transgression`: the variation of the two-form.
* `FurtherTheory.Faithful.trace_commutator_factor`, `FurtherTheory.Faithful.trace_variation_factor`:
  the forms for a matrix `P = h * u` with `u * h = 1`.
-/

open Matrix

noncomputable section

namespace FurtherTheory.Faithful

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]

/-- The trace of the product of three derivatives of an idempotent matrix is zero. -/
theorem trace_mul_mul_of_idempotent {P X Y Z : Matrix ι ι R} (hP : P * P = P)
    (hX : P * X + X * P = X) (hY : P * Y + Y * P = Y) (hZ : P * Z + Z * P = Z) :
    (X * Y * Z).trace = 0 := by
  have h0 : P * X * P = 0 := by
    have h := congrArg (P * ·) hX
    simp only [mul_add, ← mul_assoc, hP] at h
    exact left_eq_add.1 h.symm
  have hW : P * (Y * Z) = Y * Z * P := by
    rw [← mul_assoc, eq_sub_of_add_eq hY, sub_mul, mul_assoc Y P Z, eq_sub_of_add_eq hZ, mul_sub,
      sub_sub_cancel, mul_assoc]
  have h1 : (P * X * (Y * Z)).trace = 0 := by
    conv_lhs => rw [← hP]
    rw [mul_assoc P P, mul_assoc P (P * X), trace_mul_comm, mul_assoc (P * X), ← hW, ← mul_assoc,
      h0, zero_mul, trace_zero]
  have h2 : (X * P * (Y * Z)).trace = 0 := by
    conv_lhs => rw [← hP]
    rw [← mul_assoc X P P, mul_assoc (X * P), hW, ← mul_assoc (X * P), trace_mul_comm,
      ← mul_assoc P, ← mul_assoc P X, h0, zero_mul, trace_zero]
  rw [mul_assoc, ← hX, add_mul, trace_add, h1, h2, add_zero]

/-- **The variation of the closed two-form of an idempotent matrix.**  Here `P'`, `A` and `B` are
derivatives of `P`, and `A'`, `B'` are derivatives of `A` and `B`. -/
theorem trace_transgression {P P' A B : Matrix ι ι R} (hP : P * P = P) (hP' : P * P' + P' * P = P')
    (hA : P * A + A * P = A) (hB : P * B + B * P = B) (A' B' : Matrix ι ι R) :
    ((A * P' + P * A' - (A' * P + P' * A)) * B).trace -
        ((B * P' + P * B' - (B' * P + P' * B)) * A).trace =
      (P' * (A * B - B * A) + P * (A' * B + A * B' - (B' * A + B * A'))).trace := by
  have e1 := trace_mul_mul_of_idempotent hP hP' hA hB
  have e2 := trace_mul_mul_of_idempotent hP hP' hB hA
  have e3 : (A * P' * B).trace = (P' * B * A).trace := by rw [mul_assoc, trace_mul_comm]
  have e4 : (B * P' * A).trace = (P' * A * B).trace := by rw [mul_assoc, trace_mul_comm]
  have e5 : (A' * P * B).trace = (P * B * A').trace := by rw [mul_assoc, trace_mul_comm]
  have e6 : (B' * P * A).trace = (P * A * B').trace := by rw [mul_assoc, trace_mul_comm]
  simp only [add_mul, sub_mul, mul_add, mul_sub, trace_add, trace_sub, ← mul_assoc, e1, e2, e3, e4,
    e5, e6]
  ring

variable [DecidableEq κ] {h h₁ h₂ : Matrix ι κ R} {u u₁ u₂ : Matrix κ ι R} (hu : u * h = 1)

include hu

/-- The product of `u` with the derivative of `h * u`. -/
theorem mul_factor : u * (h₁ * u + h * u₁) = u * h₁ * u + u₁ := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

variable (h1 : u₁ * h + u * h₁ = 0)

include h1

/-- The product of the derivative of `h * u` with `h`. -/
theorem factor_mul : (h₁ * u + h * u₁) * h = h₁ - h * (u * h₁) := by
  rw [Matrix.add_mul, Matrix.mul_assoc, hu, Matrix.mul_one, Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h1, Matrix.mul_neg, sub_eq_add_neg]

/-- The two-form of an idempotent matrix `h * u`. -/
theorem trace_commutator_factor (h2 : u₂ * h + u * h₂ = 0) :
    (h * u * ((h₁ * u + h * u₁) * (h₂ * u + h * u₂) -
      (h₂ * u + h * u₂) * (h₁ * u + h * u₁))).trace = (u₁ * h₂).trace - (u₂ * h₁).trace := by
  have key : ∀ {a b : Matrix ι κ R} {x y : Matrix κ ι R}, x * h + u * a = 0 → y * h + u * b = 0 →
      (h * u * ((a * u + h * x) * (b * u + h * y))).trace =
        (x * b).trace + (u * a * (u * b)).trace := fun {a b x y} hx hy => by
    have e4 : (u * a * u + x) * (b - h * (u * b)) = x * b + u * a * (u * b) := by
      have e5 : u * a * u * (h * (u * b)) = u * a * (u * b) := by
        rw [Matrix.mul_assoc (u * a), ← Matrix.mul_assoc u h, hu, Matrix.one_mul]
      have e6 : x * (h * (u * b)) = -(u * a * (u * b)) := by
        rw [← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hx, Matrix.neg_mul]
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, e5, e6, Matrix.mul_assoc (u * a) u b]
      abel
    rw [Matrix.mul_assoc h, trace_mul_comm, ← Matrix.mul_assoc u, mul_factor hu, Matrix.mul_assoc,
      factor_mul hu hy, e4, trace_add]
  rw [mul_sub, trace_sub, key h1 h2, key h2 h1, trace_mul_comm (u * h₁)]
  ring

/-- The one-form of a variation of an idempotent matrix `h * u`. -/
theorem trace_variation_factor {P' : Matrix ι ι R} (hP' : u * P' * h = 0) :
    ((h * u * P' - P' * (h * u)) * (h₁ * u + h * u₁)).trace =
      (u * P' * h₁).trace - (u₁ * P' * h).trace := by
  have e3 : (h * u * P' * (h₁ * u + h * u₁)).trace = (u * P' * h₁).trace := by
    rw [Matrix.mul_assoc h, Matrix.mul_assoc h, trace_mul_comm, Matrix.mul_assoc, factor_mul hu h1,
      Matrix.mul_sub, ← Matrix.mul_assoc (u * P') h, hP', Matrix.zero_mul, sub_zero]
  have e4 : (P' * (h * u) * (h₁ * u + h * u₁)).trace = (u₁ * P' * h).trace := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc, mul_factor hu, trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc _ u, Matrix.mul_assoc _ (u * P'), hP',
      Matrix.mul_zero, zero_add]
  rw [sub_mul, trace_sub, e3, e4]

end FurtherTheory.Faithful
