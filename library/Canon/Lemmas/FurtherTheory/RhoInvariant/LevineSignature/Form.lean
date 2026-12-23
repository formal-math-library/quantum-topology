/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.CircleMean
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.Classes
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.Ordinary
import Canon.Lemmas.LevineTristram.SEquivalence

/-!
# The Levine–Tristram form over the Laurent polynomials

The matrix `(1 - t) S + (1 - t⁻¹) Sᵀ` over the group algebra of the integers has the
Levine–Tristram forms of `S` as its values on the circle.  So its `L²`-signature is the mean of
their signatures.

## Main results

* `FurtherTheory.Rho.levineMatrix_map_circleEval`: the values on the circle.
* `FurtherTheory.Rho.eq_zero_of_vecMul_levineMatrix`: the matrix is nonsingular.
* `FurtherTheory.Rho.isL2Signature_smul_levineMatrix`: its `L²`-signature.
-/

open GroupRing TopologicalFour.InfiniteRank
open FurtherTheory.RhoInvariant (levineMatrix)
open scoped Matrix Real ComplexConjugate

noncomputable section

namespace FurtherTheory.Rho

variable {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ)

/-- The quotient of the matrix by `t - 1`. -/
def levineQuotient : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ (Multiplicative ℤ)) :=
  Matrix.of fun i j => MonoidAlgebra.single (Multiplicative.ofAdd (-1)) ((S j i : ℤ) : ℂ) -
    MonoidAlgebra.single 1 ((S i j : ℤ) : ℂ)

/-- The matrix is divisible by `t - 1`. -/
theorem levineMatrix_apply_eq (i j : Fin n) :
    levineMatrix S i j = subOne * levineQuotient S i j := by
  simp only [levineMatrix, levineQuotient, Matrix.of_apply, subOne, sub_mul, mul_sub, one_mul,
    MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]
  rw [Int.cast_add, MonoidAlgebra.single_add]
  simp only [add_neg_cancel, ofAdd_zero]
  abel

/-- The quotient at `t = 1`. -/
theorem levineQuotient_map :
    (levineQuotient S).map (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1) =
      (Sᵀ - S).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [levineQuotient]

/-- The values on the circle are the Levine–Tristram forms. -/
theorem levineMatrix_map_circleEval (θ : ℝ) :
    (levineMatrix S).map (circleEval θ) = S.levineTristramForm (Complex.exp (θ * Complex.I)) := by
  ext i j
  simp [levineMatrix, Matrix.levineTristramForm, circleEval_single, ← Complex.exp_conj]
  ring

/-- The matrix is hermitian. -/
theorem levineMatrix_symm (i j : Fin n) :
    levineMatrix S i j = adjointElement (levineMatrix S j i) := by
  simp only [levineMatrix, Matrix.of_apply, adjointElement_sub, adjointElement_single, inv_one,
    ← ofAdd_neg, neg_neg, map_intCast, add_comm (S j i)]
  abel

variable {S}

/-- The quotient is nonsingular at `t = 1` if `S - Sᵀ` is nonsingular. -/
theorem det_levineQuotient_map_ne_zero (hS : (S - Sᵀ).det ≠ 0) :
    ((levineQuotient S).map (MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ) 1)).det ≠ 0 := by
  rw [levineQuotient_map, ← Int.cast_det, Int.cast_ne_zero, ← Matrix.det_transpose,
    Matrix.transpose_sub, Matrix.transpose_transpose]
  exact hS

/-- The matrix kills no row if `S - Sᵀ` is nonsingular. -/
theorem eq_zero_of_vecMul_levineMatrix (hS : (S - Sᵀ).det ≠ 0)
    {d : Fin n → MonoidAlgebra ℂ (Multiplicative ℤ)} (hd : (levineMatrix S).vecMul d = 0) :
    d = 0 := by
  refine Matrix.eq_zero_of_vecMul_eq_zero ?_ hd
  have h : levineMatrix S = subOne • levineQuotient S := Matrix.ext (levineMatrix_apply_eq S)
  rw [h, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ subOne_ne_zero) fun h0 =>
    det_levineQuotient_map_ne_zero hS ?_
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, h0, map_zero]

/-- Congruence by a nonsingular matrix keeps the signature of a hermitian matrix. -/
theorem hermitianSignature_congr {A P : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hP : IsUnit P.det) : (Pᴴ * A * P).hermitianSignature = A.hermitianSignature := by
  have h := Matrix.signature_realification_congr hA hP
  rw [Matrix.signature_realification_eq_roots hA, Matrix.signature_realification_eq_roots
    (Matrix.isHermitian_conjTranspose_mul_mul P hA)] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- Congruent integer matrices have Levine–Tristram forms of equal signature. -/
theorem hermitianSignature_levineTristramForm_congr (S : Matrix (Fin n) (Fin n) ℤ)
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnit P.det) (ω : ℂ) :
    ((Pᵀ * S * P).levineTristramForm ω).hermitianSignature =
      (S.levineTristramForm ω).hermitianSignature := by
  rw [Matrix.ltForm_congr, hermitianSignature_congr (Matrix.isHermitian_ltForm ω S)]
  rw [← Int.cast_det]
  exact (Int.castRingHom ℂ).isUnit_map hP

/-- **The `L²`-signature of the matrix** and of its positive multiples is the mean over the circle
of the Levine–Tristram signatures. -/
theorem isL2Signature_smul_levineMatrix (S : Matrix (Fin n) (Fin n) ℤ) {κ : ℝ} (hκ : 0 < κ) :
    IsL2Signature ((κ : ℂ) • levineMatrix S) ((∫ θ in -π..π,
      ((S.levineTristramForm (Complex.exp (θ * Complex.I))).hermitianSignature : ℝ)) /
        (2 * π)) := by
  have h := RhoInvariant.isL2Signature_circle (A := (κ : ℂ) • levineMatrix S) fun i j => by
    rw [Matrix.smul_apply, Matrix.smul_apply, levineMatrix_symm S i j, Algebra.smul_def,
      Algebra.smul_def, adjointElement_mul, mul_comm, MonoidAlgebra.coe_algebraMap]
    simp
  have e : ∀ θ : ℝ, (((κ : ℂ) • levineMatrix S).map (circleEval θ)).hermitianSignature =
      (S.levineTristramForm (Complex.exp (θ * Complex.I))).hermitianSignature := fun θ => by
    have hP : IsUnit ((Real.sqrt κ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
      simp [(Real.sqrt_pos.2 hκ).ne']
    rw [← hermitianSignature_congr (Matrix.isHermitian_ltForm _ S) hP,
      ← levineMatrix_map_circleEval]
    congr 1
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, map_smul]
    simp [Matrix.conjTranspose_smul, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hκ.le]
  simpa only [e] using h

end FurtherTheory.Rho
