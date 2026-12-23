/-
Operators of Dirac type on closed manifolds whose adjoint is bounded below.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing

/-!
# Operators whose adjoint is bounded below

On a closed manifold an operator of Dirac type whose formal adjoint is bounded below is surjective,
the dimension of its kernel is its index, and it has the same lower bound on the orthogonal
complement of the kernel.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.surjective_of_le`: the operator is surjective.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.norm_le_of_mem_orthogonal`: the lower bound.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (IsAdjointPair IsDiracSymbol IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- On a closed manifold the zero function is proper. -/
theorem MetricFrame.isExhaustion_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {n : ℕ} (T : MetricFrame I M n) :
    IsExhaustion T.frame fun _ : M => (0 : ℝ) :=
  ⟨contMDiff_const, fun R => (isClosed_le continuous_const continuous_const).isCompact, 0,
    fun x i => by
      rw [frameDeriv, mfderiv_const]
      exact abs_zero.le⟩

section AdjointPair

variable {X Y P Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  {j : X →L[ℝ] P} {D : X →L[ℝ] Q} {j' : Y →L[ℝ] Q} {D' : Y →L[ℝ] P} {A c : ℝ}

/-- **Adjoint pairs bounded below.**  If `D'` is bounded below, its adjoint `D` has the same lower
bound on the orthogonal complement of its kernel. -/
theorem _root_.FurtherProofs.PropertyP.IsAdjointPair.le_of_inner_eq_zero
    (h : IsAdjointPair j' D' j D) (hA : ∀ y, ‖y‖ ≤ A * ‖D' y‖) (hc : 0 < c)
    (hle : ∀ y, c * ‖j' y‖ ≤ ‖D' y‖) {x : X} (hx : ∀ z, D z = 0 → ⟪j x, j z⟫ = 0) :
    c * ‖j x‖ ≤ ‖D x‖ := by
  have hcl : IsClosed (D'.range : Set P) := by
    refine (AddMonoidHomClass.antilipschitz_of_bound D' (K := ⟨max A 0, le_max_right _ _⟩)
      fun y => ?_).isClosed_range D'.uniformContinuous
    exact (hA y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have : CompleteSpace D'.range := hcl.completeSpace_coe
  obtain ⟨y, hy : D' y = j x⟩ : j x ∈ D'.range := by
    rw [← Submodule.orthogonal_orthogonal D'.range]
    refine (Submodule.mem_orthogonal' _ _).2 fun q hq => ?_
    obtain ⟨z, rfl, hz⟩ := h.exists_eq q 0 fun y => by
      rw [inner_zero_left, real_inner_comm]
      exact hq _ ⟨y, rfl⟩
    exact hx z hz
  have h1 : ‖D' y‖ ^ 2 = ⟪j' y, D x⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← h.inner_eq, hy]
  have h2 : ‖D' y‖ ^ 2 * c ≤ ‖D' y‖ * ‖D x‖ := by
    rw [h1, mul_comm]
    exact (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hc.le).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hle y) (norm_nonneg _)))
  rw [← hy]
  obtain h0 | h0 := (norm_nonneg (D' y)).eq_or_lt
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h0
    linarith [h2]

end AdjointPair

namespace IsParallelSymbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W}
  {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {c N : ℝ}
  (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) (hc : 0 < c)
  (hle : ∀ K : F'.jets, c * ‖F'.jetValue K‖ ≤ ‖F'.formalAdjoint γ B K‖)
include h hγ hc hle

/-- **The operator is surjective.** -/
theorem surjective_of_le : Function.Surjective (F.diracOperator γ B) := by
  obtain ⟨N', hN'⟩ := F'.exists_isCurvatureBound
  have hcl := (h.isFredholm_of_compactSpace hγ B).1.isClosed_range
  have : CompleteSpace (F.diracOperator γ B).range := hcl.completeSpace_coe
  refine LinearMap.range_eq_top.1 ((Submodule.orthogonal_eq_bot_iff).1
    ((Submodule.eq_bot_iff _).2 fun q hq => ?_))
  obtain ⟨K, rfl, hK⟩ := (h.isAdjointPair hγ T.isExhaustion_zero hN' B).exists_eq q 0 fun J => by
    rw [inner_zero_left, real_inner_comm]
    exact hq _ ⟨J, rfl⟩
  have h1 := hle K
  rw [hK, norm_zero] at h1
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc)

/-- The dimension of the kernel is the index. -/
theorem finrank_ker_of_le :
    (finrank ℝ (F.diracOperator γ B).ker : ℤ) = (F.diracOperator γ B).toLinearMap.index :=
  (LinearMap.index_of_surjective (h.surjective_of_le hγ hc hle)).symm

/-- The lower bound for the values of the sections which are orthogonal to the kernel in `L²`. -/
theorem norm_jetValue_le_of_inner_eq_zero {J : F.jets}
    (hJ : ∀ K ∈ (F.diracOperator γ B).ker, ⟪F.jetValue J, F.jetValue K⟫ = 0) :
    c * ‖F.jetValue J‖ ≤ ‖F.diracOperator γ B J‖ := by
  obtain ⟨N, hN⟩ := F.exists_isCurvatureBound
  obtain ⟨N', hN'⟩ := F'.exists_isCurvatureBound
  have h1 := h.adjoint.isAdjointPair hγ.adjoint T.isExhaustion_zero hN
    (ContinuousLinearMap.adjoint B)
  have h2 : F.formalAdjoint (fun i => -ContinuousLinearMap.adjoint (γ i))
      (ContinuousLinearMap.adjoint B) = F.diracOperator γ B := by simp [MetricBundle.formalAdjoint]
  rw [h2] at h1
  refine h1.le_of_inner_eq_zero (A := 1 + (1 + n ^ 2 * N' + ‖B‖) / c) (fun K => ?_) hc hle hJ
  have h3 := h.adjoint.norm_le_diracOperator hγ.adjoint hN' (ContinuousLinearMap.adjoint B) K
  rw [LinearIsometryEquiv.norm_map] at h3
  have h4 : 0 ≤ (1 + n ^ 2 * N' + ‖B‖) / c := by have := hN'.nonneg; positivity
  have h5 := mul_le_mul_of_nonneg_left (hle K) h4
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at h5
  rw [one_add_mul]
  exact h3.trans (add_le_add le_rfl h5)

/-- **The lower bound on the orthogonal complement of the kernel** in `L²_1`. -/
theorem norm_le_of_mem_orthogonal (hN : F.IsCurvatureBound N) {J : F.jets}
    (hJ : J ∈ (F.diracOperator γ B).kerᗮ) :
    ‖J‖ ≤ (1 + (1 + n ^ 2 * N + ‖B‖) / c) * ‖F.diracOperator γ B J‖ := by
  set D := F.diracOperator γ B
  have hf : FiniteDimensional ℝ D.ker := (h.isFredholm_of_compactSpace hγ B).1.finite_ker
  set S := D.ker.map (F.jetValue : F.jets →ₗ[ℝ] Lp V 2 T.volume)
  obtain ⟨w, hw, hw' : F.jetValue w = _⟩ := S.starProjection_apply_mem (F.jetValue J)
  have h1 : D (J - w) = D J := by rw [map_sub, show D w = 0 from hw, sub_zero]
  have h2 := h.norm_jetValue_le_of_inner_eq_zero hγ hc hle (J := J - w) fun K hK => by
    rw [map_sub, hw', real_inner_comm]
    exact S.sub_starProjection_mem_orthogonal (F.jetValue J) _ ⟨K, hK, rfl⟩
  have h3 := h.norm_le_diracOperator hγ hN B (J - w)
  rw [h1] at h2 h3
  have h4 : 0 ≤ (1 + n ^ 2 * N + ‖B‖) / c := by have := hN.nonneg; positivity
  have h5 := mul_le_mul_of_nonneg_left h2 h4
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at h5
  have h6 : ‖J‖ ≤ ‖J - w‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sub_sq_real, (Submodule.mem_orthogonal' _ _).1 hJ w hw]
    linarith [sq_nonneg ‖w‖]
  rw [one_add_mul]
  exact h6.trans (h3.trans (add_le_add le_rfl h5))

end IsParallelSymbol

end FurtherProofs.InstantonKnot
