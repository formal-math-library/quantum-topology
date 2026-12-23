/-
The determinant of a symmetric bilinear form that is bounded by a Hermitian form.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Symmetric bilinear forms bounded by Hermitian forms

## Main result

* `FurtherNotions.MongeAmpere.norm_det_le_of_posDef`: the determinant of a complex symmetric bilinear
  form is at most a multiple of that of a positive definite Hermitian form which bounds it.
-/

open scoped ComplexOrder Matrix MatrixOrder

noncomputable section

namespace FurtherNotions.MongeAmpere

variable {n : ℕ} {K M : Matrix (Fin n) (Fin n) ℂ} {B : ℝ}

/-- The entries of a symmetric bilinear form that is bounded by the square of the norm. -/
theorem norm_apply_le_of_forall (hM : M.IsSymm)
    (h : ∀ u, ‖u ⬝ᵥ M *ᵥ u‖ ≤ B * ∑ i, ‖u i‖ ^ 2) (a b : Fin n) : ‖M a b‖ ≤ B := by
  have h1 : ∀ i j, Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := fun i j => by simp
  have h2 : M b a = M a b := hM.apply a b
  rcases eq_or_ne a b with rfl | hab
  · have h3 := h (Pi.single a 1)
    rw [h1, Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (by simp)] at h3
    simpa using h3
  have hs : ∀ ε : ℂ, ‖ε‖ = 1 → ∑ i, ‖(Pi.single a 1 + ε • Pi.single b 1 : Fin n → ℂ) i‖ ^ 2 = 2 :=
    fun ε hε => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩), Finset.sum_eq_zero]
      · simp [hab, hab.symm, hε]
        norm_num
      · intro i hi
        simp only [Finset.mem_erase] at hi
        simp [hi.1, hi.2.1]
  have h3 := h (Pi.single a 1 + (1 : ℂ) • Pi.single b 1)
  have h4 := h (Pi.single a 1 + (-1 : ℂ) • Pi.single b 1)
  rw [hs _ (by simp)] at h3 h4
  have h5 : (4 : ℂ) * M a b = (Pi.single a 1 + (1 : ℂ) • Pi.single b 1) ⬝ᵥ M *ᵥ
      (Pi.single a 1 + (1 : ℂ) • Pi.single b 1) - (Pi.single a 1 + (-1 : ℂ) • Pi.single b 1) ⬝ᵥ
        M *ᵥ (Pi.single a 1 + (-1 : ℂ) • Pi.single b 1) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, h2]
    ring
  have h6 := congrArg norm h5
  rw [norm_mul, Complex.norm_ofNat] at h6
  linarith [norm_sub_le ((Pi.single a 1 + (1 : ℂ) • Pi.single b 1) ⬝ᵥ M *ᵥ
      (Pi.single a 1 + (1 : ℂ) • Pi.single b 1)) ((Pi.single a 1 + (-1 : ℂ) • Pi.single b 1) ⬝ᵥ
        M *ᵥ (Pi.single a 1 + (-1 : ℂ) • Pi.single b 1))]

/-- **The determinant of a symmetric bilinear form** that is bounded by a Hermitian form. -/
theorem norm_det_le_of_posDef (hK : K.PosDef) (hM : M.IsSymm)
    (h : ∀ y, ‖y ⬝ᵥ M *ᵥ y‖ ≤ B * (star y ⬝ᵥ K *ᵥ y).re) :
    ‖M.det‖ ≤ n.factorial * B ^ n * K.det.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hK.posSemidef.nonneg
  have hdet : (star C * C).det = ((‖C.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, RCLike.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hC : IsUnit C.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hK.det_pos.ne' ?_
    rw [hdet, h0]
    simp
  set T := C⁻¹
  have hCT : C * T = 1 := C.mul_nonsing_inv hC
  have h1 : ∀ a b, ‖(Tᵀ * M * T) a b‖ ≤ B := norm_apply_le_of_forall
    (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM, Matrix.mul_assoc]) fun u => by
    have h2 := h (T *ᵥ u)
    have h3 : star (T *ᵥ u) ⬝ᵥ (star C * C) *ᵥ T *ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ C, hCT, Matrix.one_mulVec,
        Matrix.star_eq_conjTranspose, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        Matrix.mulVec_mulVec, hCT, Matrix.one_mulVec]
      simp [dotProduct, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [h3, Complex.ofReal_re] at h2
    refine le_trans (le_of_eq (congrArg norm ?_)) h2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have h2 := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) h1
  have h3 : M.det = (Tᵀ * M * T).det * C.det ^ 2 := by
    have h4 := congrArg Matrix.det hCT
    rw [Matrix.det_mul, Matrix.det_one] at h4
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    linear_combination (-(M.det * (C.det * T.det + 1))) * h4
  rw [hdet, Complex.ofReal_re, h3, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa using h2

end FurtherNotions.MongeAmpere

end
