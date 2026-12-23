/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Unipotent
import Canon.Lemmas.OblomkovRozansky.GeneratorLoci

/-!
# The potential as a pairing with a mixed frame of `X`

The potential of `𝒳_2` is bilinear in the matrices `g₂⁻¹ X g₁` and `g₁⁻¹ g₂`. Their entries below
the diagonal cut out the support of the unit of convolution.

## Main definitions

* `FurtherNotions.OblomkovRozansky.mixedX`: the matrix `g₂⁻¹ X g₁`.
* `FurtherNotions.OblomkovRozansky.mixedRow`, `FurtherNotions.OblomkovRozansky.mixedRowWeight`: these
  entries and the characters of their generators.

## Main results

* `FurtherNotions.OblomkovRozansky.potential_eq_trace_mixedX`.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky FurtherTheory.EquivariantSplitting

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The matrix `g₂⁻¹ X g₁`. -/
def mixedX (z : (configurationSpace n 2).Point) : Matrix (Fin n) (Fin n) ℂ :=
  ((z.g 1)⁻¹).val * z.X * (z.g 0).val

theorem mixedX_smul (s : EquivGroup (GL (Fin n) ℂ) n 2) (z : (configurationSpace n 2).Point) :
    mixedX (s • z) = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
      (borelMat n (s.2.1 1) * mixedX z * borelMat n (s.2.1 0)⁻¹) := by
  have hg : ∀ k, (s • z).g k = s.1 * z.g k * (s.2.1 k : GL (Fin n) ℂ)⁻¹ := smul_g s z
  have hX : (s • z).X = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (s.1.val * z.X * (s.1⁻¹).val) := smul_X s z
  simp only [mixedX, hg, hX, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rfl

/-- The potential is bilinear in `g₂⁻¹ X g₁` and `u = g₁⁻¹ g₂`. -/
theorem potential_eq_trace_mixedX (z : (configurationSpace n 2).Point) : potential n z =
    ((mixedX z * z.Y 0 - z.Y 1 * mixedX z) * transition z).trace := by
  have h0 : mixedX z * z.Y 0 * transition z =
      ((z.g 1)⁻¹).val * (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val)) * (z.g 1).val := by
    simp [mixedX, transition, Matrix.mul_assoc]
  have h1 : z.Y 1 * mixedX z * transition z = z.Y 1 * ((z.g 1)⁻¹).val * z.X * (z.g 1).val := by
    simp [mixedX, transition, Matrix.mul_assoc]
  rw [Matrix.sub_mul, h0, h1, trace_sub, trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, Matrix.one_mul, potential, Matrix.mul_sub, trace_sub]
  congr 1
  rw [trace_mul_comm (_ * z.X), trace_mul_comm z.X]
  simp only [Matrix.mul_assoc]

/-- The entries below the diagonal of `g₂⁻¹ X g₁` and of `g₁⁻¹ g₂`. -/
def mixedRow (a : Root n 2) (z : (configurationSpace n 2).Point) : ℂ :=
  if a.copy = 0 then mixedX z a.col a.row else transition z a.col a.row

/-- The characters of the generators of the entries `mixedRow`. -/
def mixedRowWeight (a : Root n 2) (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  if a.copy = 0 then s.2.2.2 * s.2.2.1 ^ 2 * s.2.1 0 a.row * (s.2.1 1 a.col)⁻¹
  else s.2.2.2 * s.2.1 1 a.row * (s.2.1 0 a.col)⁻¹

end FurtherNotions.OblomkovRozansky
