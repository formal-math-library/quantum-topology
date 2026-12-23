/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.KroneckerProduct
import Canon.Lemmas.KTheory.Banach.FiniteVectors
import Canon.Lemmas.KTheory.Banach.Induction
import Canon.Lemmas.WittenVolume.MatrixAverage
import Mathlib.Analysis.Complex.Tietze
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Representations of closed subgroups of compact groups

The coefficients of the continuous matrix representations of a compact group are dense in its
continuous functions.  So every continuous matrix representation of a closed subgroup is a direct
summand of the restriction of one of the group.

## Main results

* `KTheory.exists_coefficient_norm_sub_lt`: density of the coefficients.
* `KTheory.hasRestrictedSummands_of_isClosedEmbedding`: representations of closed subgroups.
-/

noncomputable section

open Matrix MeasureTheory Topology WittenVolume
open scoped Kronecker

namespace KTheory

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The coefficients of matrix representations are dense** in the continuous functions on a
compact group. -/
theorem exists_coefficient_norm_sub_lt {n : ℕ} (f : Fin n → C(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ) (b : Fin k → ℂ) (a : Matrix (Fin k) (Fin n) ℂ),
      Continuous π ∧ ∀ g j, ‖∑ l, (∑ m, π g m l * b m) * a l j - f j g‖ < ε := by
  let τ : G →* (C(G, ℂ) →L[ℂ] C(G, ℂ)) :=
    { toFun := fun g => ContinuousMap.compCLM ℂ ℂ ⟨(· * g), continuous_mul_const g⟩
      map_one' := ContinuousLinearMap.ext fun f => ContinuousMap.ext fun x =>
        congrArg f (mul_one x)
      map_mul' := fun g h => ContinuousLinearMap.ext fun f => ContinuousMap.ext fun x =>
        congrArg f (mul_assoc x g h).symm }
  have hτ : ∀ f, Continuous fun g => τ g f := fun f =>
    ContinuousMap.continuous_of_continuous_uncurry _
      (f.continuous.comp (f := fun q : G × G => q.2 * q.1) (continuous_snd.mul continuous_fst))
  obtain ⟨k, π, b, a, hπ, hb, ha⟩ := exists_matrixRepresentation_norm_sub_lt hτ f hε
  refine ⟨k, π, fun m => b m 1, a, hπ, fun g j => lt_of_le_of_lt (le_of_eq ?_)
    ((ContinuousMap.norm_lt_iff _ hε).1 (ha j) g)⟩
  have h : ∀ l, b l g = ∑ m, π g m l * b m 1 := fun l => by
    have h := congrArg (fun f : C(G, ℂ) => f 1) (hb g l)
    simpa [τ, ContinuousMap.sum_apply] using h
  simp [ContinuousMap.sum_apply, h, mul_comm]

variable [Group K] [TopologicalSpace K] {φ : K →* G}

/-- A representation of a closed subgroup is near a compression of the restriction of one of the
group. -/
theorem exists_compression_norm_sub_lt (hφ : IsClosedEmbedding φ) {n : ℕ}
    {σ : K →* Matrix (Fin n) (Fin n) ℂ} (hσ : Continuous σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (π : G →* Matrix (Fin m) (Fin m) ℂ) (A : Matrix (Fin m) (Fin n) ℂ)
      (B : Matrix (Fin n) (Fin m) ℂ), Continuous π ∧
        ∀ h i j, ‖(B * π (φ h) * A - σ h) i j‖ < ε := by
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  choose f hf using fun p : Fin (n * n) => ContinuousMap.exists_extension hφ
    ⟨fun h => σ h (e.symm p).1 (e.symm p).2, hσ.matrix_elem _ _⟩
  obtain ⟨k, π, b, a, hπ, ha⟩ := exists_coefficient_norm_sub_lt f hε
  let A : Matrix (Fin n × Fin k) (Fin n) ℂ := Matrix.of fun p j => a p.2 (e (p.1, j))
  let B : Matrix (Fin n) (Fin n × Fin k) ℂ := Matrix.of fun i p => if i = p.1 then b p.2 else 0
  refine ⟨n * k, CommutingMaps.prodRep 1 π, A.submatrix finProdFinEquiv.symm id,
    B.submatrix id finProdFinEquiv.symm, ?_, fun h i j => ?_⟩
  · refine continuous_matrix fun p q => ?_
    exact (hπ.matrix_elem _ _).const_mul _
  · refine lt_of_le_of_lt (le_of_eq ?_) (ha (φ h) (e (i, j)))
    have hfσ : f (e (i, j)) (φ h) = σ h i j := by
      simpa using DFunLike.congr_fun (hf (e (i, j))) h
    have hP : B.submatrix id finProdFinEquiv.symm * CommutingMaps.prodRep 1 π (φ h) *
        A.submatrix finProdFinEquiv.symm id =
          B * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ π (φ h)) * A := by
      simp [CommutingMaps.prodRep, submatrix_mul_equiv]
    rw [hP, Matrix.sub_apply, hfσ]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, A, B, Matrix.one_apply, mul_comm (b _)]

/-- **Every representation of a closed subgroup of a compact group is a summand of a restricted
one.** -/
theorem hasRestrictedSummands_of_isClosedEmbedding [IsTopologicalGroup K]
    (hφ : IsClosedEmbedding φ) : HasRestrictedSummands φ := fun n σ hσ => by
  have : CompactSpace K := hφ.compactSpace
  borelize K
  let μ : Measure K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    simpa using Measure.haarMeasure_self (G := K) (K₀ := ⊤)⟩
  -- the entries of the representation are bounded
  obtain ⟨C, hC⟩ : ∃ C, ∀ h i j, ‖σ h i j‖ ≤ C := by
    choose C hC using fun p : Fin n × Fin n => isCompact_univ.exists_bound_of_continuousOn
      (hσ.matrix_elem p.1 p.2).continuousOn
    obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
    exact ⟨D, fun h i j => (hC (i, j) h trivial).trans (hD ⟨_, rfl⟩)⟩
  have hD : 0 < (n + 1 : ℝ) * (|C| + 1) := by positivity
  obtain ⟨m, π, A, B, hπ, hAB⟩ := exists_compression_norm_sub_lt hφ hσ
    (ε := (2 * (n + 1 : ℝ))⁻¹ / ((n + 1) * (|C| + 1))) (by positivity)
  have hπφ : Continuous (π.comp φ) := hπ.comp hφ.continuous
  let T : Matrix (Fin n) (Fin m) ℂ := matrixAvg μ fun a => σ a * B * (π.comp φ) a⁻¹
  have hT : ∀ h, σ h * T = T * π (φ h) := matrixAvg_intertwines μ hσ hπφ B
  have hc : Continuous fun a => σ a * B * (π.comp φ) a⁻¹ :=
    (hσ.matrix_mul continuous_const).matrix_mul (hπφ.comp continuous_inv)
  -- the average is nearly a left inverse
  have hTA : ∀ i j, ‖(T * A - 1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ (2 * (n + 1) : ℝ)⁻¹ := by
    intro i j
    have hcA : Continuous fun a => σ a * B * (π.comp φ) a⁻¹ * A := hc.matrix_mul continuous_const
    have h : (T * A - 1 : Matrix (Fin n) (Fin n) ℂ) i j =
        ∫ a, (σ a * (B * π (φ a⁻¹) * A - σ a⁻¹)) i j ∂μ := by
      have h₁ : ∀ a, σ a * (B * π (φ a⁻¹) * A - σ a⁻¹) = σ a * B * (π.comp φ) a⁻¹ * A - 1 :=
        fun a => by
          rw [Matrix.mul_sub, ← map_mul, mul_inv_cancel, map_one]
          simp only [Matrix.mul_assoc, MonoidHom.comp_apply]
      simp only [h₁, Matrix.sub_apply]
      rw [integral_sub (integrable_entry μ hcA i j) (integrable_const _),
        ← matrixAvg_mul_const μ A _ (integrable_entry μ hc)]
      simp
    rw [h]
    have hle : ∀ a, ‖(σ a * (B * π (φ a⁻¹) * A - σ a⁻¹)) i j‖ ≤ (2 * (n + 1) : ℝ)⁻¹ := fun a => by
      rw [Matrix.mul_apply]
      refine (norm_sum_le_of_le _ fun k _ => (norm_mul_le _ _).trans (mul_le_mul
        ((hC a i k).trans (le_abs_self C)) (hAB a⁻¹ k j).le (norm_nonneg _)
          (abs_nonneg C))).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_div_assoc', div_le_iff₀ hD, mul_comm]
      gcongr <;> linarith
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hle)
  have hdet : (T * A).det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    have h₁ : ∑ j ∈ Finset.univ.erase k, ‖(T * A) k j‖ ≤ n * (2 * (n + 1) : ℝ)⁻¹ := by
      refine (Finset.sum_le_card_nsmul _ _ (2 * (n + 1) : ℝ)⁻¹ fun j hj => ?_).trans
        (le_of_le_of_eq (nsmul_le_nsmul_left (by positivity) (Finset.card_le_univ _)) (by simp))
      simpa [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm] using hTA k j
    have h₂ : 1 ≤ ‖(T * A) k k‖ + (2 * (n + 1) : ℝ)⁻¹ := by
      have h := norm_sub_norm_le (1 : ℂ) (1 - (T * A) k k)
      have h' := hTA k k
      rw [Matrix.sub_apply, Matrix.one_apply_eq, norm_sub_rev] at h'
      rw [norm_one, sub_sub_cancel] at h
      linarith
    have h₃ : (n + 1) * (2 * (n + 1) : ℝ)⁻¹ = 1 / 2 := by field_simp
    linarith
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin m) (Fin n) ℂ, T * R = 1 := ⟨A * (T * A)⁻¹, by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]⟩
  refine ⟨m, π, matrixAvg μ fun a => (π.comp φ) a * R * σ a⁻¹, T, hπ, ?_,
    fun h => matrixAvg_intertwines μ (π := π.comp φ) hπφ hσ R h, hT⟩
  have hR' : Continuous fun a => (π.comp φ) a * R * σ a⁻¹ :=
    (hπφ.matrix_mul continuous_const).matrix_mul (hσ.comp continuous_inv)
  rw [← matrixAvg_const_mul μ _ _ (integrable_entry μ hR')]
  have hone : ∀ a, T * ((π.comp φ) a * R * σ a⁻¹) = 1 := fun a => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, MonoidHom.comp_apply, ← hT, Matrix.mul_assoc _ T,
      hR, Matrix.mul_one, ← map_mul, mul_inv_cancel, map_one]
  simp only [hone]
  ext x y
  simp

end KTheory

end
