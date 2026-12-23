/-
Bounds for the poles of the second row of polynomials of matrices.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleRows
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowPoints
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Bounds for the poles of the second row

The second row of the polynomials of matrices has simple poles along the zeros of the function `f`.
There the first row is a multiple of the residue of the second one, and so it bounds the residue.

## Main results

* `SymplecticKhovanov.exists_norm_coeff_le_of_mul`: quotients by linear factors are bounded.
* `SymplecticKhovanov.exists_norm_poleFunction_mul_le`: the poles are simple, and the first row
  bounds their size.
-/

open Filter Polynomial FurtherProofs.SeidelSmith Set
open scoped ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- The norm of a point of the slice is bounded by the coefficients of its polynomials. -/
theorem exists_norm_le_of_coeff (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : Slice n) (C : ℝ), 0 ≤ C →
    (∀ a b, ∀ i < n, ‖(tail y a b).coeff i‖ ≤ C) → ‖y‖ ≤ K * C := by
  let Φ : Slice n →ₗ[ℂ] (Fin n × Fin 2 × Fin 2 → ℂ) :=
    (WithLp.linearEquiv 2 ℂ _).toLinearMap ∘ₗ (sliceDirection n).subtype
  obtain ⟨K, -, hK⟩ := Φ.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 ((WithLp.linearEquiv 2 ℂ _).injective.comp Subtype.val_injective))
  refine ⟨K, K.2, fun y C hC h => ?_⟩
  have h1 : ‖y‖ ≤ K * ‖Φ y‖ := by simpa using hK.le_mul_norm_sub y 0
  refine h1.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hC).2 fun q => ?_) K.2)
  have h2 := h q.2.1 q.2.2 (n - 1 - q.1) (by have := q.1.2; omega)
  simp only [coeff_tail] at h2
  exact h2

/-- The quotients of polynomials by linear factors are bounded, if one of them is monic. -/
theorem exists_norm_coeff_le_of_mul (n : ℕ) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℂ) (P : Fin 2 → ℂ[X]),
    (∀ b, (P b).degree < n) → (P 0).coeff (n - 1) = 1 →
      (∀ b k, ‖((X - Polynomial.C q) * P b).coeff k‖ ≤ R) → ∀ b k, ‖(P b).coeff k‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℂ) (P : ℂ[X]), P.degree < n → ‖q‖ ≤ |R| + 1 →
      (∀ k, ‖((X - Polynomial.C q) * P).coeff k‖ ≤ R) → ∀ k, n ≤ k + i → ‖P.coeff k‖ ≤ C := by
    intro i
    induction i with
    | zero => exact ⟨0, le_rfl, fun q P hP _ _ k hk => (norm_eq_zero.2
        (coeff_eq_zero_of_degree_lt (hP.trans_le (Nat.cast_le.2 hk)))).le⟩
    | succ i ih =>
      obtain ⟨C, hC, h⟩ := ih
      refine ⟨|R| + (|R| + 1) * C, by positivity, fun q P hP hq hR k hk => ?_⟩
      have h1 : P.coeff k = ((X - Polynomial.C q) * P).coeff (k + 1) + q * P.coeff (k + 1) := by
        rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, sub_add_cancel]
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ((hR _).trans (le_abs_self R)) ?_)
      rw [norm_mul]
      exact mul_le_mul hq (h q P hP hq hR _ (by omega)) (norm_nonneg _) (by positivity)
  obtain ⟨C, hC, h⟩ := h n
  refine ⟨C, hC, fun q P hP h1 hR b k => h q (P b) (hP b) ?_ (hR b) k (by omega)⟩
  have h0 : P 0 ≠ 0 := fun h0 => by simp [h0] at h1
  have h2 : ((X - Polynomial.C q) * P 0).Monic := (monic_X_sub_C _).mul
    (monic_of_degree_le (n - 1) (degree_le_of_natDegree_le (by
      have := (natDegree_lt_iff_degree_lt h0).2 (hP 0)
      omega)) h1)
  have h3 := (IsRoot.norm_lt_cauchyBound h2.ne_zero (a := q) (by simp)).le
  rw [cauchyBound, h2.leadingCoeff, nnnorm_one, div_one] at h3
  refine (NNReal.coe_le_coe.2 (h3.trans (add_le_add_left (Finset.sup_le fun k _ =>
    (show ‖((X - Polynomial.C q) * P 0).coeff k‖₊ ≤ ‖R‖₊ from
      (hR 0 k).trans (le_abs_self R))) 1))).trans_eq (by simp)

variable {m : ℕ}

/-- The coefficients of the first row. -/
theorem norm_coeff_rowPolynomial_le (w : Fin 2 → Fin (m + 1) → ℂ) (b : Fin 2) (k : ℕ) :
    ‖(rowPolynomial w b).coeff k‖ ≤ max ‖w‖ 1 := by
  by_cases hk : k < m + 1
  · have h1 := apply_eq_coeff w b ⟨k, hk⟩
    have h2 : (Matrix.scalar (Fin 2) (X ^ (m + 1) : ℂ[X]) 0 b).coeff k = 0 := by
      fin_cases b <;> simp [coeff_X_pow, hk.ne]
    rw [coeff_sub, h2, zero_sub] at h1
    rw [← norm_neg, ← h1]
    exact ((norm_le_pi_norm (w b) ⟨k, hk⟩).trans (norm_le_pi_norm w b)).trans (le_max_left _ _)
  · rw [rowPolynomial, coeff_sub, coeff_eq_zero_of_degree_lt ((mem_degreeLT.1
      (rowTail_mem b w)).trans_le (Nat.cast_le.2 (not_lt.1 hk))), sub_zero]
    refine le_trans ?_ (le_max_right _ 1)
    fin_cases b
    · simp only [Fin.zero_eta, Matrix.scalar_apply, Matrix.diagonal_apply_eq, coeff_X_pow]
      split_ifs <;> simp
    · simp

/-- **The poles are simple**, and the first row bounds their size. -/
theorem exists_norm_poleFunction_mul_le (R : ℝ) : ∃ C : ℝ, ∀ z₀ : Slice (m + 1),
    poleFunction (m + 1) z₀ = 0 → ‖poleRow z₀‖ ≤ R → ∀ᶠ z in 𝓝 z₀, poleFunction (m + 1) z ≠ 0 →
      ‖poleFunction (m + 1) z‖ * ‖poleMap z‖ ≤ C := by
  obtain ⟨K, hK, hKn⟩ := exists_norm_le_of_coeff (m + 1)
  obtain ⟨C₀, hC₀, hdiv⟩ := exists_norm_coeff_le_of_mul (m + 1) (max R 1)
  refine ⟨K * (C₀ + 1), fun z₀ h0 hR => ?_⟩
  have hP := hdiv _ (poleMatrix z₀ 1) (fun b => mem_degreeLT.1 (poleMatrix_one_mem z₀ b))
    (coeff_poleMatrix m.succ_ne_zero z₀) fun b k => by
      rw [← rowPolynomial_poleRow_of_eq_zero h0]
      exact (norm_coeff_rowPolynomial_le _ b k).trans (max_le_max_right 1 hR)
  have hL : ∀ L : Slice (m + 1) →ₗ[ℂ] ℂ, IsHolomorphicAt (fun z => C (L z)) z₀ := fun L =>
    .C (LinearMap.toContinuousLinearMap L).contDiff.contDiffAt
  have hf := hL (poleFunction (m + 1))
  have hX := fun P => IsHolomorphicAt.const (v := z₀) P
  have hM := isHolomorphicAt_poleMatrix z₀ 1
  have hT : ∀ a b, ∃ T : Slice (m + 1) → ℂ[X], IsHolomorphicAt T z₀ ∧
      (∀ z, poleFunction (m + 1) z ≠ 0 → C (poleFunction _ z) * tail (poleMap z) a b = T z) ∧
        ∀ i, ‖(T z₀).coeff i‖ ≤ C₀ := by
    refine Fin.forall_fin_two.2 ⟨fun b => ⟨fun z => C (poleFunction _ z) * rowTail b (poleRow z),
      hf.mul fun i => ?_, fun z _ => congrArg _ (rowTail_rowCoeff (poleMap z) b).symm,
        fun i => by simpa [h0] using hC₀⟩, Fin.forall_fin_two.2
      ⟨⟨_, (hX 0).sub (hM 0), fun z hz => ?_, fun i => by simpa using hP 0 i⟩,
        ⟨_, (hf.mul (hX (X ^ (m + 1)))).sub ((hM 1).add (hf.mul (((hX X).add
          (hL (poleShift (m + 1)))).mul (hM 0)))), fun z hz => ?_,
            fun i => by simpa [h0] using hP 1 i⟩⟩⟩
    · exact (LinearMap.toContinuousLinearMap (lcoeff ℂ i ∘ₗ rowTail b)).contDiff.contDiffAt.comp z₀
        contDiff_poleRow.contDiffAt
    · rw [(poleMatrix_eq m.succ_ne_zero hz).1, blockPolynomial]
      simp
    · have h1 := (poleMatrix_eq m.succ_ne_zero hz).2.1
      have h2 : tail (poleMap z) 1 1 = X ^ (m + 1) - blockPolynomial (poleMap z) 1 1 := by
        simp [blockPolynomial]
      rw [h1, h2]
      ring
  choose T hT hTz hT0 using hT
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ a b, ∀ i : Fin (m + 1), ‖(T a b z).coeff i‖ ≤ C₀ + 1 := by
    simp only [eventually_all]
    exact fun a b i => (hT a b i).continuousAt.norm.eventually_le_const
      ((hT0 a b i).trans_lt (lt_add_one C₀))
  filter_upwards [hev] with z hz hz0
  rw [← norm_smul]
  refine hKn _ _ (by positivity) fun a b i hi => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_C_mul, hTz a b z hz0]
  exact hz a b ⟨i, hi⟩

end SymplecticKhovanov
