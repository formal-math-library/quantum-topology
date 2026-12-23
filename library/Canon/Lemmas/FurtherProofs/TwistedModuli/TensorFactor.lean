/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.Conjugate
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Matrices on a tensor product

A matrix `F` on the tensor product of two spaces is determined up to matrices on the first space by
the product of `F` on the first two of three factors and its inverse on the first and the third.

## Main results

* `TwistedModuli.exists_eq_mul_kronecker`: matrices that differ on the first factor only.
* `TwistedModuli.exists_conj_mem_unitaryGroup`: a factor of unitary matrices is unitary.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace TwistedModuli

variable {α β R : Type*}

/-- The exchange of the second and the third factor. -/
def exchange (α β : Type*) : (α × β) × β ≃ (α × β) × β where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]

/-- The matrix `F` on the first and second factor times its inverse on the first and third. -/
noncomputable def factorRatio (F : Matrix (α × β) (α × β) R) :
    Matrix ((α × β) × β) ((α × β) × β) R :=
  F ⊗ₖ 1 * (F⁻¹ ⊗ₖ 1).submatrix (exchange α β) (exchange α β)

/-- The ratio changes like `F` if matrices on the factors are applied. -/
theorem factorRatio_mul {F F' X : Matrix (α × β) (α × β) R} {A : Matrix α α R} {B : Matrix β β R}
    (hF : IsUnit F.det) (hF' : IsUnit F'.det) (h : F' * A ⊗ₖ B = X * F) :
    factorRatio F' * (X ⊗ₖ B).submatrix (exchange α β) (exchange α β) =
      X ⊗ₖ B * factorRatio F := by
  have h1 : F'⁻¹ * X = A ⊗ₖ B * F⁻¹ := by
    rw [← mul_nonsing_inv_cancel_right _ X hF, ← h, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul _ hF', one_mul]
  have h2 : ((A ⊗ₖ B) ⊗ₖ B).submatrix (exchange α β) (exchange α β) = (A ⊗ₖ B) ⊗ₖ B := by
    ext ⟨⟨a, p⟩, q⟩ ⟨⟨b, s⟩, t⟩
    exact mul_right_comm _ _ _
  rw [factorRatio, factorRatio, mul_assoc, submatrix_mul_equiv, ← mul_kronecker_mul, h1, one_mul,
    ← mul_one B, mul_kronecker_mul, ← submatrix_mul_equiv _ _ _ (exchange α β), mul_one, h2,
    ← mul_assoc, ← mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, h, one_mul, mul_one]

/-- The change of the ring. -/
theorem factorRatio_map {S : Type*} [CommRing S]
    {F : Matrix (α × β) (α × β) R} (hF : IsUnit F.det) (f : R →+* S) :
    factorRatio (F.map f) = (factorRatio F).map f := by
  have h1 : (F.map f)⁻¹ = F⁻¹.map f := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.map_mul, mul_nonsing_inv _ hF]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have h2 (Y : Matrix (α × β) (α × β) R) : Y.map f ⊗ₖ (1 : Matrix β β S) = (Y ⊗ₖ 1).map f := by
    ext x y
    simp [one_apply, apply_ite f]
  rw [factorRatio, factorRatio, Matrix.map_mul, h1, h2, h2]
  rfl

/-- **Matrices with the same ratio** differ by a matrix on the first factor. -/
theorem exists_eq_mul_kronecker {F F' : Matrix (α × β) (α × β) R}
    (hF : IsUnit F.det) (hF' : IsUnit F'.det) (h : factorRatio F = factorRatio F') (q : β) :
    F = F' * (F'⁻¹ * F).submatrix (·, q) (·, q) ⊗ₖ (1 : Matrix β β R) := by
  have h1 := congrArg (F'⁻¹ ⊗ₖ 1 * · * (F ⊗ₖ 1).submatrix (exchange α β) (exchange α β)) h
  simp only [factorRatio, mul_assoc, submatrix_mul_equiv] at h1
  simp only [← mul_assoc, ← mul_kronecker_mul, one_mul, nonsing_inv_mul _ hF,
    nonsing_inv_mul _ hF', one_kronecker_one, submatrix_one_equiv, mul_one] at h1
  have h2 : F'⁻¹ * F = (F'⁻¹ * F).submatrix (·, q) (·, q) ⊗ₖ (1 : Matrix β β R) := by
    ext ⟨a, p⟩ ⟨b, s⟩
    simpa [exchange] using congrFun (congrFun h1 ((a, p), q)) ((b, s), q)
  rw [← h2, mul_nonsing_inv_cancel_left _ _ hF']

/-- **A factor of unitary matrices** with a unitary factor is conjugate to unitary matrices. -/
theorem exists_conj_mem_unitaryGroup [Nonempty β] {ι : Type*} {R : ι → Matrix α α ℂ}
    {S : ι → specialUnitaryGroup β ℂ} {T : ι → Matrix (α × β) (α × β) ℂ}
    {k : Matrix (α × β) (α × β) ℂ} (hk : IsUnit k.det) (hT : ∀ x, T x ∈ unitaryGroup (α × β) ℂ)
    (h : ∀ x, T x * k = k * R x ⊗ₖ (S x).1) :
    ∃ c : Matrix α α ℂ, c.det = 1 ∧ ∀ x, c * R x * c⁻¹ ∈ unitaryGroup α ℂ := by
  let J : Matrix ((α × β) × β) α ℂ := of fun x a => if x.1 = (a, x.2) then 1 else 0
  have hJ (X : Matrix α α ℂ) : J * X = (X ⊗ₖ 1) ⊗ₖ 1 * J := by
    ext ⟨⟨i, p⟩, q⟩ a
    simp [J, mul_apply, Fintype.sum_prod_type, one_apply, ite_and]
  have hJ' (x) : (1 ⊗ₖ (S x).1) ⊗ₖ (S x).1.map star * J = J := by
    ext ⟨⟨i, p⟩, q⟩ a
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff.1 (S x).2.1) p) q
    simp only [mul_apply, star_apply, one_apply, Complex.star_def] at h1
    simp [J, mul_apply, Fintype.sum_prod_type, one_apply, ite_and, h1]
  let K : Matrix ((α × β) × β) α ℂ := k ⊗ₖ 1 * J
  have hK (x) : K * R x = T x ⊗ₖ (S x).1.map star * K :=
    calc K * R x = k ⊗ₖ 1 * ((R x ⊗ₖ 1) ⊗ₖ 1 * ((1 ⊗ₖ (S x).1) ⊗ₖ (S x).1.map star * J)) := by
          rw [hJ', ← hJ]; exact Matrix.mul_assoc _ _ _
      _ = (k * R x ⊗ₖ (S x).1) ⊗ₖ (S x).1.map star * J := by
          simp only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = T x ⊗ₖ (S x).1.map star * K := by
          rw [← h, show K = k ⊗ₖ 1 * J from rfl, ← Matrix.mul_assoc, ← mul_kronecker_mul,
            Matrix.mul_one]
  have hp : (Kᴴ * K).PosDef := PosDef.conjTranspose_mul_self _ fun v w hvw => by
    have h1 := (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det (k ⊗ₖ (1 : Matrix β β ℂ))).2 (by
      rw [det_kronecker, det_one, one_pow, mul_one]; exact hk.pow _))) (a₁ := J *ᵥ v) (a₂ := J *ᵥ w)
        (by rwa [mulVec_mulVec, mulVec_mulVec])
    obtain ⟨q⟩ := ‹Nonempty β›
    ext a
    simpa [J, mulVec, dotProduct] using congrFun h1 ((a, q), q)
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  have hR (x) : (R x)ᴴ * (cᴴ * c) * R x = cᴴ * c := by
    have h1 := mem_unitaryGroup_iff'.1 (kronecker_mem_unitary (hT x) (conjHom β (S x)).2.1)
    rw [← star_eq_conjTranspose c, ← hc]
    calc (R x)ᴴ * (Kᴴ * K) * R x = (K * R x)ᴴ * (K * R x) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Kᴴ * (star (T x ⊗ₖ (conjHom β (S x)).1) * T x ⊗ₖ (conjHom β (S x)).1) * K := by
          rw [hK, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
          rfl
      _ = Kᴴ * K := by rw [h1, Matrix.mul_one]
  have hdet : c.det ≠ 0 := fun h0 => by
    have h1 := (isUnit_iff_isUnit_det _).mp hp.isUnit
    rw [hc, det_mul, h0, mul_zero] at h1
    exact not_isUnit_zero h1
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ Fintype.card α = c.det⁻¹ := by
    obtain h0 | h0 := (Fintype.card α).eq_zero_or_pos
    · have := Fintype.card_eq_zero_iff.1 h0
      exact ⟨1, by simp⟩
    · exact IsAlgClosed.exists_pow_nat_eq _ h0
  have hs' : (s • c).det = 1 := by rw [det_smul, hs, inv_mul_cancel₀ hdet]
  refine ⟨s • c, hs', fun x => mem_unitaryGroup_iff'.2 ?_⟩
  have h2 : (R x)ᴴ * ((s • c)ᴴ * (s • c)) * R x = (s • c)ᴴ * (s • c) := by
    simp only [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, hR]
  generalize s • c = d at hs' h2
  calc star (d * R x * d⁻¹) * (d * R x * d⁻¹) = (d⁻¹)ᴴ * ((R x)ᴴ * (dᴴ * d) * R x) * d⁻¹ := by
        simp only [star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    _ = (d * d⁻¹)ᴴ * (d * d⁻¹) := by
        rw [h2, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ (hs' ▸ isUnit_one), conjTranspose_one, Matrix.one_mul]

end TwistedModuli
