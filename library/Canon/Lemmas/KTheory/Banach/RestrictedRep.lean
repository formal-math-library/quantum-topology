/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WittenVolume.CharacterDense
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Representations of a subgroup inside restricted representations

Let `φ : H → G` be an injective continuous homomorphism from a compact group to a group with a
faithful continuous matrix representation.  Every continuous matrix representation of `H` is a
direct summand of the restriction of one of `G`: the averages of the rank one operators give
intertwiners out of restricted representations, their images span by the theorem of Stone and
Weierstrass, and a surjective intertwiner of representations of a compact group splits.

## Main results

* `KTheory.RestrictedRep.exists_surjective_intertwiner`: a restricted representation maps onto
  the given one.
* `KTheory.RestrictedRep.exists_summand`: the given representation is a direct summand.
-/

open Matrix MeasureTheory WittenVolume

namespace KTheory.RestrictedRep

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {n : ℕ}

/-- The images in `ℂ^n` of the intertwiners to `σ` out of restrictions of continuous matrix
representations of `G`. -/
def IsImage (φ : H →* G) (σ : H →* Matrix (Fin n) (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) :
    Prop :=
  ∃ (m : ℕ) (π : G →* Matrix (Fin m) (Fin m) ℂ) (T : Matrix (Fin n) (Fin m) ℂ),
    Continuous π ∧ (∀ h, T * π (φ h) = σ h * T) ∧ W = LinearMap.range T.mulVecLin

variable {φ : H →* G} {σ : H →* Matrix (Fin n) (Fin n) ℂ}

omit [TopologicalSpace H] in
/-- Two images lie in a third, that of the block diagonal representation. -/
theorem IsImage.exists_le {W W' : Submodule ℂ (Fin n → ℂ)} (hW : IsImage φ σ W)
    (hW' : IsImage φ σ W') : ∃ W'', IsImage φ σ W'' ∧ W ≤ W'' ∧ W' ≤ W'' := by
  obtain ⟨a, π, T, hπ, hT, rfl⟩ := hW
  obtain ⟨b, θ, S, hθ, hS, rfl⟩ := hW'
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let ψ : G →* Matrix (Fin (a + b)) (Fin (a + b)) ℂ :=
    (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp
      { toFun := fun g => Matrix.fromBlocks (π g) 0 0 (θ g)
        map_one' := by simp
        map_mul' := fun g h => by simp [fromBlocks_multiply] }
  let U : Matrix (Fin n) (Fin (a + b)) ℂ := (fromCols T S).submatrix id e.symm
  refine ⟨_, ⟨a + b, ψ, U,
    (hπ.matrix_fromBlocks continuous_const continuous_const hθ).matrix_reindex e e,
    fun h => ?_, rfl⟩, ?_, ?_⟩
  · show U * (Matrix.fromBlocks (π (φ h)) 0 0 (θ (φ h))).submatrix e.symm e.symm = σ h * U
    rw [← submatrix_mul _ _ _ _ _ e.symm.bijective, fromCols_mul_fromBlocks,
      Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add, hT, hS, ← Matrix.mul_fromCols,
      submatrix_mul _ _ id id e.symm Function.bijective_id, submatrix_id_id]
  · rintro _ ⟨w, rfl⟩
    refine ⟨(Sum.elim w 0) ∘ e.symm, ?_⟩
    simp only [mulVecLin_apply, U, submatrix_mulVec_equiv, Function.comp_assoc]
    simp [fromCols_mulVec]
  · rintro _ ⟨w, rfl⟩
    refine ⟨(Sum.elim 0 w) ∘ e.symm, ?_⟩
    simp only [mulVecLin_apply, U, submatrix_mulVec_equiv, Function.comp_assoc]
    simp [fromCols_mulVec]

variable [IsTopologicalGroup H] [CompactSpace H] {p : Type*} [Fintype p] [DecidableEq p]

/-- A continuous representation of `H` is the image of an intertwiner out of the restriction of
a continuous representation of `G`. -/
theorem exists_surjective_intertwiner (ι : G →* Matrix p p ℂ) (hι : Continuous ι)
    (hinj : Function.Injective ι) (hφ : Continuous φ) (hφinj : Function.Injective φ)
    (hσ : Continuous σ) : IsImage φ σ ⊤ := by
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (G := H) (K₀ := ⊤)
    simpa using this⟩
  have hne : ∃ k, ∃ W, IsImage φ σ W ∧ Module.finrank ℂ W = k :=
    ⟨_, _, ⟨0, 1, 0, continuous_const, fun h => by simp, rfl⟩, rfl⟩
  classical
  obtain ⟨W, hW, hmax⟩ : ∃ W, IsImage φ σ W ∧
      ∀ W', IsImage φ σ W' → Module.finrank ℂ W' ≤ Module.finrank ℂ W := by
    let P : ℕ → Prop := fun k => ∃ W, IsImage φ σ W ∧ Module.finrank ℂ W = k
    have hbound : ∀ k, P k → k ≤ n := by
      rintro k ⟨W, -, rfl⟩
      simpa using Submodule.finrank_le W
    obtain ⟨k₀, hk₀⟩ := hne
    obtain ⟨W, hW, hWk⟩ := Nat.findGreatest_spec (P := P) (hbound k₀ hk₀) hk₀
    refine ⟨W, hW, fun W' hW' => hWk.symm ▸ ?_⟩
    exact Nat.le_findGreatest (hbound _ ⟨W', hW', rfl⟩) ⟨W', hW', rfl⟩
  suffices hsuff : W = ⊤ by rw [← hsuff]; exact hW
  have hall : ∀ W', IsImage φ σ W' → W' ≤ W := by
    intro W' hW'
    obtain ⟨W'', hW'', h₁, h₂⟩ := hW.exists_le hW'
    rwa [Submodule.eq_of_le_of_finrank_le h₁ (hmax _ hW'')]
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_top, eq_bot_iff]
  intro χ hχ
  rw [Submodule.mem_bot]
  set c : Fin n → ℂ := fun i => χ (Pi.single i 1) with hc
  have hχc : ∀ v, χ v = c ⬝ᵥ v := fun v => linearForm_apply_eq_sum χ v
  suffices hc0 : c = 0 by
    refine LinearMap.ext fun v => ?_
    simp [hχc, hc0]
  let f : Fin n → C(H, ℂ) := fun i =>
    ⟨fun h => (c ᵥ* σ h) i, (continuous_apply i).comp (continuous_const.matrix_vecMul hσ)⟩
  let R : StarSubalgebra ℂ C(H, ℂ) :=
    (representativeAlgebra G).map (ContinuousMap.compStarAlgHom' ℂ ℂ ⟨φ, hφ⟩)
  have hsep : R.toSubalgebra.SeparatesPoints := by
    intro x y hxy
    obtain ⟨q, ⟨F, hF, rfl⟩, hq⟩ :=
      separatesPoints_representativeAlgebra ι hι hinj (hφinj.ne hxy)
    exact ⟨_, ⟨_, ⟨F, hF, rfl⟩, rfl⟩, hq⟩
  have hzero : ∀ i, ∀ F ∈ R, ∫ h, f i h * F h⁻¹ ∂μ = 0 := by
    rintro i _ ⟨F, ⟨d, π, N, hπ, hF⟩, rfl⟩
    let T : Matrix (Fin n) (Fin d) ℂ → Matrix (Fin n) (Fin d) ℂ :=
      fun X => matrixAvg μ fun h => σ h * X * (π.comp φ) h⁻¹
    have hT : ∀ X, c ᵥ* T X = 0 := fun X => by
      ext l
      have hmem : IsImage φ σ (LinearMap.range (T X).mulVecLin) :=
        ⟨d, π, T X, hπ,
          fun h => (matrixAvg_intertwines μ (σ := π.comp φ) hσ (hπ.comp hφ) X h).symm, rfl⟩
      have := (Submodule.mem_dualAnnihilator χ).1 hχ _
        (hall _ hmem ⟨Pi.single l 1, rfl⟩)
      rw [hχc, mulVecLin_apply, dotProduct_mulVec, dotProduct_single, mul_one] at this
      exact this
    have hcomp : Continuous fun h : H => π (φ h⁻¹) := hπ.comp (hφ.comp continuous_inv)
    have key : ∀ k l, ∫ h, f i h * π (φ h⁻¹) k l ∂μ = 0 := fun k l => by
      have hint : ∀ j, Integrable
          (fun h => c j * (σ h * Matrix.single i k (1 : ℂ) * π (φ h⁻¹) :
            Matrix (Fin n) (Fin d) ℂ) j l) μ := fun j =>
        (continuous_const.mul (((hσ.matrix_mul continuous_const).matrix_mul
          hcomp).matrix_elem j l)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h0 := congrFun (hT (Matrix.single i k 1)) l
      simp only [vecMul, dotProduct, T, matrixAvg_apply, MonoidHom.comp_apply, Pi.zero_apply,
        ← integral_const_mul] at h0
      rw [← integral_finsetSum _ fun j _ => hint j] at h0
      rw [← h0]
      refine integral_congr_ae (.of_forall fun h => ?_)
      simp [f, vecMul, dotProduct, Finset.sum_mul, Matrix.mul_apply, Matrix.single_apply,
        ite_and, mul_assoc]
    have hint : ∀ k, ∀ l, Integrable (fun h => N l k * (f i h * π (φ h⁻¹) k l)) μ := fun k l =>
      (continuous_const.mul ((map_continuous (f i)).mul
        (hcomp.matrix_elem k l))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heq : ∀ h, f i h * ContinuousMap.compStarAlgHom' ℂ ℂ ⟨φ, hφ⟩ F h⁻¹ =
        ∑ l, ∑ k, N l k * (f i h * π (φ h⁻¹) k l) := fun h => by
      simp only [ContinuousMap.compStarAlgHom'_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, hF, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    refine (integral_congr_ae (.of_forall heq)).trans ?_
    rw [
      integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hint k l]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_finsetSum _ fun k _ => hint k l]
    exact Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, key, mul_zero]
  have hf : ∀ i, f i = 0 := by
    intro i
    let F : C(H, ℂ) := ⟨fun h => star (f i h⁻¹),
      continuous_star.comp ((map_continuous (f i)).comp continuous_inv)⟩
    have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints R hsep
    have hmem : F ∈ closure (R : Set C(H, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe, hd]
      exact Set.mem_univ _
    have hcont : Continuous fun K : C(H, ℂ) => ∫ h, f i h * K h⁻¹ ∂μ := by
      have hint : ∀ K : C(H, ℂ), Integrable (fun h => f i h * K h⁻¹) μ := fun K =>
        ((map_continuous (f i)).mul
          ((map_continuous K).comp continuous_inv)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      refine (LipschitzWith.of_dist_le_mul (K := ‖f i‖₊) fun K K' => ?_).continuous
      rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hint K) (hint K')]
      refine (norm_integral_le_of_norm_le_const (C := ‖f i‖ * ‖K - K'‖)
        (.of_forall fun h => ?_)).trans (by simp)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ h)
        (ContinuousMap.norm_coe_le_norm (K - K') h⁻¹) (norm_nonneg _) (norm_nonneg _)
    have h0 : ∫ h, f i h * F h⁻¹ ∂μ = 0 :=
      closure_minimal (s := (R : Set C(H, ℂ))) (hzero i) (isClosed_eq hcont continuous_const) hmem
    have hre : ∫ h, ‖f i h‖ ^ 2 ∂μ = 0 := by
      have : ∀ h, f i h * F h⁻¹ = ((‖f i h‖ ^ 2 : ℝ) : ℂ) := fun h => by
        simp [F, Complex.mul_conj']
      rw [integral_congr_ae (.of_forall this), integral_complex_ofReal] at h0
      exact_mod_cast h0
    ext h
    by_contra hne
    exact hre.not_gt ((map_continuous (f i)).norm.pow 2 |>.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _)
      (x := h) (by simpa using hne))
  funext i
  simpa [f] using congrFun (congrArg DFunLike.coe (hf i)) (1 : H)

/-- A continuous representation of `H` is a direct summand of the restriction of a continuous
representation of `G`: there are intertwiners `i` and `q` with `q i = 1`. -/
theorem exists_summand (ι : G →* Matrix p p ℂ) (hι : Continuous ι)
    (hinj : Function.Injective ι) (hφ : Continuous φ) (hφinj : Function.Injective φ)
    (hσ : Continuous σ) :
    ∃ (m : ℕ) (π : G →* Matrix (Fin m) (Fin m) ℂ) (i : Matrix (Fin m) (Fin n) ℂ)
      (q : Matrix (Fin n) (Fin m) ℂ), Continuous π ∧ q * i = 1 ∧
        (∀ h, π (φ h) * i = i * σ h) ∧ ∀ h, σ h * q = q * π (φ h) := by
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (G := H) (K₀ := ⊤)
    simpa using this⟩
  obtain ⟨m, π, T, hπ, hT, htop⟩ := exists_surjective_intertwiner ι hι hinj hφ hφinj hσ
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (LinearMap.range_eq_top.1 htop.symm)
  refine ⟨m, π, matrixAvg μ fun a => (π.comp φ) a * R * σ a⁻¹, T, hπ, ?_,
    fun h => matrixAvg_intertwines μ (π := π.comp φ) (hπ.comp hφ) hσ R h, fun h => (hT h).symm⟩
  have hc : Continuous fun a => (π.comp φ) a * R * σ a⁻¹ :=
    ((hπ.comp hφ).matrix_mul continuous_const).matrix_mul (hσ.comp continuous_inv)
  rw [← matrixAvg_const_mul μ _ _ (integrable_entry μ hc)]
  have hone : ∀ a, T * ((π.comp φ) a * R * σ a⁻¹) = 1 := fun a => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, MonoidHom.comp_apply, hT, Matrix.mul_assoc _ T,
      hR, Matrix.mul_one, ← map_mul, mul_inv_cancel, map_one]
  simp only [hone]
  ext x y
  simp

end KTheory.RestrictedRep
