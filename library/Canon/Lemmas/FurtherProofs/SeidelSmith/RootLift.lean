/-
Moving the roots of the determinant of a polynomial of two by two matrices.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularValues
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Moving a root

At a root `z` of the determinant of a monic polynomial `P` of `2 × 2` matrices let `E` be the
orthogonal projection to a line in the kernel of `P(z)`.  The direction `P E / (x - z)` moves this
root with speed one and keeps all others.  Its coefficients are bounded by a multiple of those of
`P`.

## Main results

* `FurtherProofs.SeidelSmith.IsMonicOfDegree.exists_rootLift`
* `FurtherProofs.SeidelSmith.IsMonicOfDegree.exists_lift`
* `FurtherProofs.SeidelSmith.exists_lift_of_mem_fibre`: the motions of a configuration lift to a
  fibre with linear growth.
-/

open Matrix Polynomial SymplecticKhovanov

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

/-- The projection to a line in the kernel of a `2 × 2` matrix. -/
theorem exists_kernel_projection {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 0) :
    ∃ E : Matrix (Fin 2) (Fin 2) ℂ, A * E = 0 ∧ E.trace = 1 ∧ ∀ a b, ‖E a b‖ ≤ 1 := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hA
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      exact hv (funext fun i => by fin_cases i <;> simp [h])
    rw [hr]
    rcases h with h | h <;> positivity
  have hr' : ∀ a, ‖v a‖ ^ 2 ≤ r := fun a => by
    fin_cases a <;> simp [hr]
  refine ⟨(r : ℂ)⁻¹ • Matrix.vecMulVec v (star v), ?_, ?_, fun a b => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hAv, Matrix.zero_vecMulVec, smul_zero]
  · have h : v 0 * star (v 0) + v 1 * star (v 1) = (r : ℂ) := by
      rw [hr]
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      rfl
    rw [Matrix.trace_smul, Matrix.trace_fin_two, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Pi.star_apply, h, smul_eq_mul, inv_mul_cancel₀ (by exact_mod_cast hr0.ne')]
  · rw [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, norm_smul, norm_mul, norm_star,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0, mul_one]
    nlinarith [hr' a, hr' b, sq_nonneg (‖v a‖ - ‖v b‖)]

/-- The coefficients of the quotient by a linear factor. -/
theorem norm_coeff_divByMonic_le {p : ℂ[X]} (hp : p.natDegree ≤ n) {z : ℂ} {R M : ℝ} (hR : 1 ≤ R)
    (hz : ‖z‖ ≤ R) (hM : ∀ i, ‖p.coeff i‖ ≤ M) (i : ℕ) :
    ‖(p /ₘ (X - C z)).coeff i‖ ≤ n * R ^ n * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h : ∀ j ∈ Finset.Icc (i + 1) p.natDegree, ‖z ^ (j - (i + 1)) * p.coeff j‖ ≤ R ^ n * M :=
      fun j hj => by
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ (hM j) (norm_nonneg _) (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hR ?_)
    have := (Finset.mem_Icc.1 hj).2.trans hp
    omega
  rw [coeff_divByMonic_X_sub_C, mul_assoc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul, Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)

/-- **The direction that moves a root.** -/
theorem IsMonicOfDegree.exists_rootLift {P : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hP : IsMonicOfDegree n P) (hn : 1 ≤ n) {z : ℂ} (hz : P.det.eval z = 0) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ[X], (∀ a b, (T a b).degree < n) ∧
      (T 0 0).coeff (n - 1) + (T 1 1).coeff (n - 1) = 1 ∧ (X - C z) * mixedDet P T = P.det ∧
        ∀ R M : ℝ, 1 ≤ R → ‖z‖ ≤ R → (∀ a b i, ‖(P a b).coeff i‖ ≤ M) →
          ∀ a b i, ‖(T a b).coeff i‖ ≤ n * R ^ n * (2 * M) := by
  obtain ⟨E, hE, hE1, hE2⟩ := exists_kernel_projection (A := P.map (eval z)) (by
    rwa [← coe_evalRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det])
  have h2 : ∀ a b, (P * E.map C) a b = P a 0 * C (E 0 b) + P a 1 * C (E 1 b) := fun a b => by
    simp [Matrix.mul_apply]
  have h3 : ∀ a b, (P * E.map C) a b = (X - C z) * ((P * E.map C) a b /ₘ (X - C z)) := fun a b => by
    refine (mul_divByMonic_eq_iff_isRoot.2 ?_).symm
    have h := congrFun₂ hE a b
    rw [IsRoot, h2]
    simpa [Matrix.mul_apply] using h
  have h4 : ∀ a b i, ((P * E.map C) a b).coeff i =
      (P a 0).coeff i * E 0 b + (P a 1).coeff i * E 1 b := fun a b i => by
    rw [h2, coeff_add, coeff_mul_C, coeff_mul_C]
  have h5 : ∀ a b, ((P * E.map C) a b).natDegree ≤ n := fun a b =>
    natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
      rw [h4, coeff_eq_zero_of_natDegree_lt ((hP.natDegree_le _ _).trans_lt hk),
        coeff_eq_zero_of_natDegree_lt ((hP.natDegree_le _ _).trans_lt hk), zero_mul, zero_mul,
        add_zero]
  refine ⟨Matrix.of fun a b => (P * E.map C) a b /ₘ (X - C z), fun a b => ?_, ?_, ?_,
    fun R M hR hzR hM a b i => ?_⟩
  · rw [Matrix.of_apply, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_divByMonic_X_sub_C, Finset.Icc_eq_empty (by have := h5 a b; omega), Finset.sum_empty]
  · have h6 : ∀ a b, ((P * E.map C) a b /ₘ (X - C z)).coeff (n - 1) = E a b := fun a b => by
      rw [coeff_divByMonic_X_sub_C_rec, Nat.sub_add_cancel hn, h4, hP.coeff_eq, hP.coeff_eq,
        coeff_divByMonic_X_sub_C, Finset.Icc_eq_empty (by have := h5 a b; omega), Finset.sum_empty]
      fin_cases a <;> simp
    rw [Matrix.of_apply, Matrix.of_apply, h6, h6, ← Matrix.trace_fin_two, hE1]
  · have h6 : (X - C z) * mixedDet P (Matrix.of fun a b => (P * E.map C) a b /ₘ (X - C z)) =
        mixedDet P (P * E.map C) := by
      simp only [mixedDet, Matrix.of_apply]
      linear_combination P 0 1 * h3 1 0 + P 1 0 * h3 0 1 - P 0 0 * h3 1 1 - P 1 1 * h3 0 0
    rw [h6]
    have h7 : C (E 0 0) + C (E 1 1) = 1 := by rw [← C_add, ← Matrix.trace_fin_two, hE1, C_1]
    simp only [mixedDet, h2, Matrix.det_fin_two]
    linear_combination (P 0 0 * P 1 1 - P 0 1 * P 1 0) * h7
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 0)
    refine norm_coeff_divByMonic_le (h5 a b) hR hzR (fun i => ?_) i
    rw [h4, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    · rw [norm_mul, ← mul_one M]
      exact mul_le_mul (hM _ _ _) (hE2 _ _) (norm_nonneg _) hM0

/-- **Moving all roots.** -/
theorem IsMonicOfDegree.exists_lift {P : Matrix (Fin 2) (Fin 2) ℂ[X]} (hP : IsMonicOfDegree n P)
    (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : P.det = ∏ k, (X - C (μ k))) {R M : ℝ} (hR : 1 ≤ R)
    (hμR : ∀ k, ‖μ k‖ ≤ R) (hM : ∀ a b i, ‖(P a b).coeff i‖ ≤ M) (t : Fin (2 * n) → ℂ) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ[X], (∀ a b, (T a b).degree < n) ∧
      (T 0 0).coeff (n - 1) + (T 1 1).coeff (n - 1) = ∑ k, t k ∧
        mixedDet P T = ∑ k, C (t k) * ∏ j ∈ Finset.univ.erase k, (X - C (μ j)) ∧
          ∀ a b i, ‖(T a b).coeff i‖ ≤ 2 * n * (‖t‖ * (n * R ^ n * (2 * M))) := by
  have h : ∀ k, ∃ T : Matrix (Fin 2) (Fin 2) ℂ[X], (∀ a b, (T a b).degree < n) ∧
      (T 0 0).coeff (n - 1) + (T 1 1).coeff (n - 1) = 1 ∧
        mixedDet P T = ∏ j ∈ Finset.univ.erase k, (X - C (μ j)) ∧
          ∀ a b i, ‖(T a b).coeff i‖ ≤ n * R ^ n * (2 * M) := fun k => by
    have h1 := Finset.mul_prod_erase Finset.univ (fun j => X - C (μ j)) (Finset.mem_univ k)
    obtain ⟨T, h2, h3, h4, h5⟩ := hP.exists_rootLift hn (z := μ k) (by
      rw [hμ, ← h1, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul])
    refine ⟨T, h2, h3, ?_, h5 _ _ hR (hμR k) hM⟩
    rw [hμ, ← h1] at h4
    exact mul_left_cancel₀ (X_sub_C_ne_zero _) h4
  choose T h2 h3 h4 h5 using h
  have h6 : ∀ a b i, ((∑ k, t k • T k) a b).coeff i = ∑ k, t k * (T k a b).coeff i :=
    fun a b i => by simp [Matrix.sum_apply, finsetSum_coeff]
  refine ⟨∑ k, t k • T k, fun a b => (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_, ?_, ?_,
    fun a b i => ?_⟩
  · rw [h6]
    exact Finset.sum_eq_zero fun k _ => by
      rw [(degree_lt_iff_coeff_zero _ _).1 (h2 k a b) i hi, mul_zero]
  · rw [h6, h6, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_add, h3, mul_one]
  · rw [← Finset.sum_congr rfl fun k _ => congrArg (C (t k) * ·) (h4 k)]
    simp only [mixedDet, Matrix.sum_apply, Matrix.smul_apply, smul_eq_C_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [h6]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (‖t‖ * (n * R ^ n * (2 * M))) fun k _ => ?_).trans ?_)
    · rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm t k) (h5 k a b i) (norm_nonneg _) (norm_nonneg _)
    · simp

/-- The coefficients are bounded by the norm. -/
theorem norm_coeff_blockPolynomial_le (y : Slice n) (a b : Fin 2) (i : ℕ) :
    ‖(blockPolynomial y a b).coeff i‖ ≤ 1 + ‖y‖ := by
  rcases lt_trichotomy i n with hi | rfl | hi
  · have h := coeff_tail y a b ⟨n - 1 - i, by omega⟩
    simp only [show n - 1 - (n - 1 - i) = i by omega] at h
    have h0 : (Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) a b).coeff i = 0 := by
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp [coeff_X_pow, hi.ne]
    rw [blockPolynomial, Matrix.sub_apply, coeff_sub, h0, zero_sub, norm_neg, h]
    exact (PiLp.norm_apply_le y.1 _).trans (le_add_of_nonneg_left zero_le_one)
  · rw [coeff_blockPolynomial]
    split_ifs <;> simp [add_nonneg]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_blockPolynomial_le y a b).trans_lt hi), norm_zero]
    positivity

/-- The norm is bounded by the coefficients. -/
theorem norm_le_of_coeff_tail {v : Slice n} {M : ℝ} (h : ∀ a b i, ‖(tail v a b).coeff i‖ ≤ M) :
    ‖v‖ ≤ n * 4 * M := by
  have h1 : v.1 = ∑ p, PiLp.single 2 p (v.1 p) := by
    ext q
    simp
  change ‖v.1‖ ≤ _
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun p _ => ?_).trans ?_)
  · rw [PiLp.norm_single, ← coeff_tail]
    exact h _ _ _
  · simp

/-- **The motions of a configuration lift to its fibre with linear growth.** -/
theorem exists_lift_of_mem_fibre (hn : 1 ≤ n) (R : ℝ) : ∃ K : ℝ, ∀ μ : Fin (2 * n) → ℂ,
    ∑ k, μ k = 0 → (∀ k, ‖μ k‖ ≤ R) → ∀ y ∈ fibre n μ, ∀ t : Fin (2 * n) → ℂ, ∑ k, t k = 0 →
      ∃ v : Slice n, mixedDet (blockPolynomial y) (tail v) =
        ∑ k, C (t k) * ∏ j ∈ Finset.univ.erase k, (X - C (μ j)) ∧
          ‖v‖ ≤ K * (1 + ‖y‖) * ‖t‖ := by
  refine ⟨n * 4 * (2 * n * (n * max 1 R ^ n * 2)), fun μ hμ hR y hy t ht => ?_⟩
  obtain ⟨T, h1, h2, h3, h4⟩ := (isMonicOfDegree_blockPolynomial y).exists_lift hn
    ((mem_fibre_iff hμ y).1 hy) (le_max_left 1 R) (fun k => (hR k).trans (le_max_right _ _))
      (norm_coeff_blockPolynomial_le y) t
  obtain ⟨v, rfl⟩ := exists_tail_eq h1 (h2.trans ht)
  exact ⟨v, h3, (norm_le_of_coeff_tail h4).trans (le_of_eq (by ring))⟩

end FurtherProofs.SeidelSmith
