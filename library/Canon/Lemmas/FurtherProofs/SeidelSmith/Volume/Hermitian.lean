import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Fibre
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Determinants of self-adjoint matrices

The `2 × 2` matrices that are self-adjoint for a metric are a real form of all of them, and their
determinants are real.
-/

open Matrix Module
open scoped ComplexConjugate

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {h P : Matrix (Fin 2) (Fin 2) ℂ}

/-- The coordinates of the conjugate transpose. -/
theorem repr_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2 ⊕ Fin 2) :
    matrixBasis.repr Mᴴ i = conj (matrixBasis.repr M i) := by
  change matrixBasis.equivFun Mᴴ i = conj (matrixBasis.equivFun M i)
  rw [matrixBasis, Basis.equivFun_ofEquivFun]
  rcases i with i | i <;> fin_cases i <;> simp <;> ring

/-- Conjugation by a matrix has determinant one. -/
theorem det_comp_conj (hu : IsUnit h.det) (M : Fin 2 ⊕ Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    matrixBasis.det (fun i => h * M i * h⁻¹) = matrixBasis.det M := by
  have h2 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, LinearMap.det (LinearMap.mulRight ℂ A) = A.det ^ 2 :=
    fun A => by
      let e := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ
      rw [← LinearMap.det_conj _ e, ← Matrix.det_transpose A, ← det_mulLeft]
      refine congrArg _ (LinearMap.ext fun M => ?_)
      simp [e]
  have h3 := matrixBasis.det_comp (LinearMap.mulRight ℂ h⁻¹ ∘ₗ LinearMap.mulLeft ℂ h) M
  rw [LinearMap.det_comp, det_mulLeft, h2, ← mul_pow, ← Matrix.det_mul, Matrix.nonsing_inv_mul _ hu,
    Matrix.det_one, one_pow, one_mul] at h3
  exact h3

/-- **The determinants of self-adjoint matrices are real.** -/
theorem conj_det_matrixBasis (hh : h.IsHermitian) (hu : IsUnit h.det)
    {M : Fin 2 ⊕ Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hM : ∀ i, (h * M i).IsHermitian) :
    conj (matrixBasis.det M) = matrixBasis.det M := by
  have h1 : conj (matrixBasis.det M) = matrixBasis.det fun i => (M i)ᴴ := by
    rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    exact (repr_conjTranspose (M j) i).symm
  rw [h1, ← det_comp_conj hu M]
  refine congrArg _ (funext fun i => ?_)
  have h2 := (hM i).eq
  rw [Matrix.conjTranspose_mul, hh.eq] at h2
  rw [← h2, Matrix.mul_nonsing_inv_cancel_right _ _ hu]

/-- **Frames of planes of self-adjoint matrices.**  A projection `P` that is self-adjoint for a
metric and its complement are completed by self-adjoint matrices between their images. -/
theorem exists_selfAdjoint_frame (hh : h.IsHermitian) (hu : IsUnit h.det)
    (hP : (h * P).IsHermitian) (hPP : P * P = P) (ht : P.trace = 1) :
    ∃ m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, (h * m i).IsHermitian ∧ (m i).trace = 0 ∧ (P * m i).trace = 0) ∧
      ∃ r : ℝ, r ≠ 0 ∧ matrixBasis.det (Sum.elim m ![P, 1 - P]) = r := by
  have hP0 : P ≠ 0 := fun h0 => by simp [h0] at ht
  have hP1 : 1 - P ≠ 0 := fun h0 => by
    rw [← sub_eq_zero.1 h0, Matrix.trace_one] at ht
    norm_num at ht
  have hP2 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have hP3 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have hP4 : Pᴴ = h * P * h⁻¹ := by
    have h2 := hP.eq
    rw [Matrix.conjTranspose_mul, hh.eq] at h2
    rw [← h2, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  obtain ⟨b, hb, hb1, hb2⟩ : ∃ b : Matrix (Fin 2) (Fin 2) ℂ, b ≠ 0 ∧ P * b = b ∧ b * P = 0 := by
    obtain ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by
      by_contra! h0
      exact hP0 (Matrix.ext h0)
    obtain ⟨k, l, hkl⟩ : ∃ k l, (1 - P) k l ≠ 0 := by
      by_contra! h0
      exact hP1 (Matrix.ext h0)
    refine ⟨P * Matrix.single j k 1 * (1 - P), fun h0 => mul_ne_zero hij hkl ?_, ?_, ?_⟩
    · have h1 := congrFun (congrFun h0 i) l
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, Matrix.zero_apply] at h1
      fin_cases j <;> fin_cases k <;> simpa [Matrix.single_apply, -Matrix.sub_apply] using h1
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]
    · rw [Matrix.mul_assoc, hP3, Matrix.mul_zero]
  let b' := h⁻¹ * bᴴ * h
  have hb3 : P * b' = 0 := by
    have h1 : P * h⁻¹ = h⁻¹ * Pᴴ := by
      rw [hP4, Matrix.mul_assoc h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc h⁻¹,
      ← Matrix.conjTranspose_mul, hb2, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hb4 : b' * P = b' := by
    have h1 : h * P = Pᴴ * h := by rw [hP4, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc h⁻¹, ← Matrix.conjTranspose_mul,
      hb1]
  have hb5 : h * b' = bᴴ * h := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have hb6 : b' ≠ 0 := fun h0 => hb (by
    rw [h0, Matrix.mul_zero] at hb5
    rw [← Matrix.conjTranspose_eq_zero, ← Matrix.mul_nonsing_inv_cancel_right _ bᴴ hu, ← hb5,
      Matrix.zero_mul])
  have ht1 : b.trace = 0 := by rw [← hb1, Matrix.trace_mul_comm, hb2, Matrix.trace_zero]
  have ht2 : b'.trace = 0 := by rw [← hb4, Matrix.trace_mul_comm, hb3, Matrix.trace_zero]
  let m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![b + b', Complex.I • (b - b')]
  have hm0 : (h * m 0).IsHermitian := by
    change (h * (b + b')).IsHermitian
    rw [mul_add, hb5, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh.eq, add_comm]
  have hm1 : (h * m 1).IsHermitian := by
    change (h * (Complex.I • (b - b'))).IsHermitian
    rw [Matrix.mul_smul, mul_sub, hb5, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hh.eq, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  refine ⟨m, Fin.forall_fin_two.2 ⟨⟨hm0, ?_, ?_⟩, hm1, ?_, ?_⟩, ?_⟩
  · change (b + b').trace = 0
    rw [Matrix.trace_add, ht1, ht2, add_zero]
  · change (P * (b + b')).trace = 0
    rw [mul_add, hb1, hb3, add_zero, ht1]
  · change (Complex.I • (b - b')).trace = 0
    rw [Matrix.trace_smul, Matrix.trace_sub, ht1, ht2, sub_zero, smul_zero]
  · change (P * (Complex.I • (b - b'))).trace = 0
    rw [Matrix.mul_smul, mul_sub, hb1, hb3, sub_zero, Matrix.trace_smul, ht1, smul_zero]
  have h1 : (h * (1 - P)).IsHermitian := by
    rw [mul_sub, mul_one]
    exact hh.sub hP
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (conj_det_matrixBasis hh hu
    (M := Sum.elim m ![P, 1 - P]) fun i => by
      rcases i with i | i <;> fin_cases i
      exacts [hm0, hm1, hP, h1])
  refine ⟨r, ?_, hr⟩
  rintro rfl
  have hli : LinearIndependent ℂ (Sum.elim m ![P, 1 - P]) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h2 : g (.inl 0) • (b + b') + g (.inl 1) • Complex.I • (b - b') +
        (g (.inr 0) • P + g (.inr 1) • (1 - P)) = 0 := by
      simpa [Fintype.sum_sum_type, Fin.sum_univ_two, m] using hg
    have h3 := congrArg (P * ·) h2
    simp only [mul_add, mul_sub, Matrix.mul_smul, hb1, hb3, hPP, mul_one, sub_self, smul_zero,
      add_zero, sub_zero, Matrix.mul_zero] at h3
    have h4 := congrArg (· * P) h3
    simp only [add_mul, Matrix.smul_mul, hb2, hPP, smul_zero, zero_add, Matrix.zero_mul] at h4
    have h5 := (smul_eq_zero.1 h4).resolve_right hP0
    rw [h5, zero_smul, add_zero, smul_smul, ← add_smul] at h3
    have h6 := (smul_eq_zero.1 h3).resolve_right hb
    have h7 := congrArg (· * P) h2
    simp only [add_mul, sub_mul, Matrix.smul_mul, hb2, hb4, hPP, one_mul, sub_self, smul_zero,
      add_zero, zero_add, zero_sub, h5, zero_smul, smul_neg, Matrix.zero_mul, smul_smul,
      ← sub_eq_add_neg, ← sub_smul] at h7
    have h8 := (smul_eq_zero.1 h7).resolve_right hb6
    have h9 : g (.inl 0) = 0 := by linear_combination (h6 + h8) / 2
    have h10 : g (.inl 1) = 0 := by
      linear_combination -Complex.I / 2 * (h6 - h8) + g (.inl 1) * Complex.I_mul_I
    rw [h5, h9, h10, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add] at h2
    have h11 := (smul_eq_zero.1 h2).resolve_right hP1
    rintro (i | i) <;> fin_cases i
    exacts [h9, h10, h5, h11]
  refine (matrixBasis.is_basis_iff_det.1 ⟨hli, hli.span_eq_top_of_card_eq_finrank' ?_⟩).ne_zero
    (hr.trans Complex.ofReal_zero)
  exact (finrank_eq_card_basis matrixBasis).symm

end FurtherProofs.SeidelSmith
