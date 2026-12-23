/-
The discriminant of a metabolic hermitian form.
-/
import Canon.Knot.CassonGordonTau
import Canon.Lemmas.Knot.MetabolicSignature
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Discriminants of metabolic forms

A hermitian form over `ℂ(t)` of rank `2 d` with an isotropic subspace of dimension `d` has
`(-1) ^ d det` a norm `f f̄`: in the basis of the isotropic vectors and their images under the
matrix its matrix is a block matrix with a zero corner and a nonsingular self-adjoint corner.

## Main results

* `FurtherTheory.CassonGordonTau.exists_discriminant_eq_norm`.
-/

open scoped LaurentPolynomial Matrix
open Knot.IsTwistedIntersectionMatrix (conjugate conjugateHom_apply)
open Knot.HasZeroCassonGordonTau (IsMetabolicForm hermitianValue det_gram_ne_zero)

noncomputable section

namespace FurtherTheory.CassonGordonTau

/-- A block matrix with a zero corner and twice the same other corner. -/
theorem det_fromBlocks_zero_corner {R : Type*} [CommRing R] {d : Type*} [Fintype d] [DecidableEq d]
    (X Y : Matrix d d R) :
    (Matrix.fromBlocks 0 X X Y).det = (-1) ^ Fintype.card d * (X.det * X.det) := by
  have h1 : (Matrix.fromBlocks (1 : Matrix d d R) 0 (-1) 1) *
      ((Matrix.fromBlocks 1 1 0 1) * Matrix.fromBlocks 0 X X Y) =
      Matrix.fromBlocks X (X + Y) 0 (-X) := by
    simp [Matrix.fromBlocks_multiply]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_neg] at h2
  linear_combination h2

/-- The matrix of a form in a basis `v, v B` whose first half is isotropic. -/
theorem fromRows_mul_mul_transpose {R : Type*} [CommRing R] {d ι : Type*} [Fintype d] [Fintype ι]
    (c : R →+* R) {B : Matrix ι ι R} (hB : (B.map c)ᵀ = B) (V : Matrix d ι R)
    (hV : V * B * (V.map c)ᵀ = 0) :
    Matrix.fromRows V (V * B) * B * ((Matrix.fromRows V (V * B)).map c)ᵀ =
      Matrix.fromBlocks 0 (V * B * ((V * B).map c)ᵀ) (V * B * ((V * B).map c)ᵀ)
        (V * B * B * ((V * B).map c)ᵀ) := by
  have hrows : ((Matrix.fromRows V (V * B)).map c)ᵀ =
      Matrix.fromCols (V.map c)ᵀ ((V * B).map c)ᵀ := by
    refine Matrix.ext fun i j => ?_
    rcases j with j | j <;> rfl
  have hVB : B * (V.map c)ᵀ = ((V * B).map c)ᵀ := by
    rw [Matrix.map_mul, Matrix.transpose_mul, hB]
  rw [hrows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, hV]
  congr 1
  rw [Matrix.mul_assoc (V * B), hVB]

/-- **The discriminant of a metabolic form is a norm**: up to a norm, `(-1) ^ d det = f f̄`. -/
theorem exists_discriminant_eq_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ[T;T⁻¹]} (hh : ∀ i j, conjugate (B j i) = B i j) (hB : IsMetabolicForm B) :
    ∃ (d : ℕ) (f g : ℂ[T;T⁻¹]), 2 * d = Fintype.card ι ∧ f ≠ 0 ∧ g ≠ 0 ∧
      (-1) ^ d * B.det * (g * conjugate g) = f * conjugate f := by
  obtain ⟨hdet, d, v, hd, hv, hiso⟩ := hB
  let c : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹] := Knot.IsTwistedIntersectionMatrix.conjugateHom
  have hc : ∀ x, c x = conjugate x := conjugateHom_apply
  have hcc : ∀ x, c (c x) = x := fun x => by
    rw [hc, hc, Knot.IsTwistedIntersectionMatrix.conjugate_conjugate]
  let V : Matrix (Fin d) ι ℂ[T;T⁻¹] := Matrix.of v
  let U : Matrix (Fin d) ι ℂ[T;T⁻¹] := V * B
  have hUind : LinearIndependent ℂ[T;T⁻¹] fun i => U i :=
    hv.map' B.vecMulLinear (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero _).2 fun x hx =>
      Matrix.eq_zero_of_vecMul_eq_zero hdet hx))
  let X : Matrix (Fin d) (Fin d) ℂ[T;T⁻¹] := U * (U.map c)ᵀ
  have hX : X.det ≠ 0 := by
    have h := det_gram_ne_zero hUind
    convert h using 2
    exact Matrix.ext fun i j => by simp [X, Matrix.mul_apply, hc]
  have hBs : (B.map c)ᵀ = B := Matrix.ext fun i j => (hc _).trans (hh i j)
  have hXs : (X.map c)ᵀ = X := by
    refine Matrix.ext fun i j => ?_
    simp only [X, Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
      hcc]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hV : V * B * (V.map c)ᵀ = 0 := by
    refine Matrix.ext fun i j => ?_
    refine Eq.trans ?_ (hiso i j)
    simp only [hermitianValue, V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, Finset.sum_mul, ← hc]
    exact Finset.sum_comm
  let P : Matrix (Fin d ⊕ Fin d) ι ℂ[T;T⁻¹] := Matrix.fromRows V U
  have hblock : P * B * (P.map c)ᵀ = Matrix.fromBlocks 0 X X (U * B * (U.map c)ᵀ) :=
    fromRows_mul_mul_transpose c hBs V hV
  let e : ι ≃ Fin d ⊕ Fin d := Fintype.equivOfCardEq (by simp [← hd, two_mul])
  let Q : Matrix ι ι ℂ[T;T⁻¹] := P.submatrix e id
  have hQ : Q * B * (Q.map c)ᵀ = (P * B * (P.map c)ᵀ).submatrix e e := by
    refine Matrix.ext fun i j => ?_
    simp [Q, Matrix.mul_apply]
  have hdetQ := congrArg Matrix.det hQ
  rw [hblock, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_fromBlocks_zero_corner, Fintype.card_fin] at hdetQ
  have hXc : c X.det = X.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.det_transpose, hXs]
  refine ⟨d, X.det, Q.det, hd, hX, fun h0 => ?_, ?_⟩
  · rw [h0, zero_mul, zero_mul] at hdetQ
    exact mul_ne_zero (pow_ne_zero d (neg_ne_zero.2 one_ne_zero)) (mul_ne_zero hX hX) hdetQ.symm
  · rw [← hc Q.det, ← hc X.det, hXc]
    have h1 : ((-1 : ℂ[T;T⁻¹]) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℂ[T;T⁻¹]) ^ d * hdetQ + (X.det * X.det) * h1

end FurtherTheory.CassonGordonTau
