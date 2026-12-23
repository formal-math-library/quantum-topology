/-
Elliptic estimates up to a compact piece on framed manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint

/-!
# Estimates on manifolds with ends

An operator of Dirac type on a framed manifold whose part of order zero commutes far out with the
functions of an exhaustion `τ`, such as an operator along the slices of an end, and which is bounded
below on functions with support far out, satisfies an elliptic estimate up to the value on a compact
piece.  All functions may be restricted to a subspace which is preserved by cut-offs.

## Main definitions

* `FurtherProofs.PropertyP.IsLayered`: operators which commute far out with functions of `τ`.

## Main results

* `FurtherProofs.PropertyP.exists_norm_le_of_farOut`: the estimate.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {B B' : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)}

/-- The bounded operator commutes with the functions of `τ` which vanish below some level. -/
def IsLayered (τ : M → ℝ) (B : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)) : Prop :=
  ∃ R : ℝ, ∀ (ψ : ℝ → ℝ) (hψ : IsBoundedCutoff e fun x => ψ (τ x)), (∀ t ≤ R, ψ t = 0) →
    ∀ f : Lp V 2 (frameVolume e), B (lpSmul V hψ f) = lpSmul W hψ (B f)

/-- Multiplication by a field commutes with functions. -/
theorem isLayered_fieldMulL {A : M → V →L[ℝ] W} (hA : MemLp A ∞ (frameVolume e)) (τ : M → ℝ) :
    IsLayered τ (fieldMulL (frameVolume e) A hA) := ⟨0, fun ψ hψ _ f => by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hA (lpSmul V hψ f), coeFn_lpSmul hψ f, coeFn_fieldMulL hA f,
    coeFn_lpSmul hψ (fieldMulL (frameVolume e) A hA f)] with x h1 h2 h3 h4
  rw [h1, h2, h4, h3, map_smul]⟩

theorem IsLayered.add (hB : IsLayered τ B) (hB' : IsLayered τ B') : IsLayered τ (B + B') := by
  obtain ⟨R, hR⟩ := hB
  obtain ⟨R', hR'⟩ := hB'
  refine ⟨max R R', fun ψ hψ h0 f => ?_⟩
  rw [_root_.add_apply, _root_.add_apply, hR ψ hψ fun t ht => h0 t (ht.trans (le_max_left _ _)),
    hR' ψ hψ fun t ht => h0 t (ht.trans (le_max_right _ _)), map_add]

/-- The adjoint commutes far out with functions of `τ`. -/
theorem IsLayered.adjoint (hB : IsLayered τ B) : IsLayered τ (ContinuousLinearMap.adjoint B) := by
  obtain ⟨R, hR⟩ := hB
  exact ⟨R, fun ψ hψ h0 f => ext_inner_right ℝ fun g => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_lpSmul, inner_lpSmul,
      ContinuousLinearMap.adjoint_inner_left, hR ψ hψ h0]⟩

theorem IsLayered.neg (hB : IsLayered τ B) : IsLayered τ (-B) := by
  obtain ⟨R, hR⟩ := hB
  exact ⟨R, fun ψ hψ h0 f => by
    rw [_root_.neg_apply, _root_.neg_apply, hR ψ hψ h0, map_neg]⟩

variable [BoundarylessManifold I M]

variable [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] {N : ℝ}
  {𝒥 : Submodule ℝ ↥(frameSobolevJets V he)}

/-- **The elliptic estimate up to a compact piece** for an operator which is bounded below on the
functions in `𝒥` with support far out. -/
theorem exists_norm_le_of_farOut {R₀ C : ℝ}
    (hC : ∀ J ∈ 𝒥, J ∈ supportedJets V he {x | R₀ ≤ τ x} →
      ‖jetValue he V J‖ ≤ C * ‖diracOperator he γ B J‖)
    (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hB : IsLayered τ B)
    (h𝒥 : ∀ (ψ : ℝ → ℝ) (hψ : IsBoundedCutoff e fun x => ψ (τ x)), ∀ J ∈ 𝒥, jetSmul he hψ J ∈ 𝒥) :
    ∃ (θ : M → ℝ) (hθ : IsBoundedCutoff e θ) (C : ℝ), HasCompactSupport θ ∧
      ∀ J ∈ 𝒥, ‖J‖ ≤ C * (‖diracOperator he γ B J‖ + ‖(jetValue he V ∘L jetSmul he hθ) J‖) := by
  obtain ⟨R₁, hB⟩ := hB
  set R := max R₀ R₁
  set T := diracOperator he γ B
  have hθ := hτ.isBoundedCutoff_step R
  have hφ := hτ.isBoundedCutoff_one_sub_step R
  have hθ' := hτ.isBoundedCutoff_step (R + 1)
  obtain ⟨b, hb⟩ := hφ.exists_bound
  -- the larger step is one where the smaller one is not constant or not zero
  have hone : ∀ x, τ x ≤ R + 1 → stepCutoff (R + 1) (τ x) = 1 := fun x hx => stepCutoff_eq_one hx
  have hder : ∀ x i, R + 1 < τ x → frameDeriv e i (fun y => 1 - stepCutoff R (τ y)) x = 0 :=
    fun x i hx => by
      have hev : (fun y => 1 - stepCutoff R (τ y)) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(isOpen_Ioi.preimage hτ.contMDiff.continuous).mem_nhds hx] with y hy
        rw [stepCutoff_eq_zero (le_of_lt hy), sub_zero]
      unfold frameDeriv
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
  set A := diracConstant γ N * (1 + ‖B‖)
  have hA : 0 ≤ A := mul_nonneg (diracConstant_pos _ N).le (by positivity)
  set S := ∑ i, |b| * ‖γ i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨_, hθ', A * (1 + |C| + 1 + |C| * S),
    hτ.hasCompactSupport_comp fun t => stepCutoff_eq_zero, fun J hJ => ?_⟩
  rw [ContinuousLinearMap.comp_apply, jetValue_jetSmul]
  set v := jetValue he V J
  have h1 : ‖lpSmul V hθ v‖ ≤ ‖lpSmul V hθ' v‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_lpSmul hθ v, coeFn_lpSmul hθ' v] with x h1 h2
    rw [h1, h2, norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt (τ x) (R + 1) with h0 | h0
    · rw [hone x h0, norm_one]
      exact abs_stepCutoff_le_one _ _
    · rw [stepCutoff_eq_zero h0.le, norm_zero]
      exact norm_nonneg _
  have h2 : ‖lpSmul W hφ (T J)‖ ≤ 1 * ‖T J‖ := by
    refine norm_fieldMulL_apply_le _ _ (ae_of_all _ fun x _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (abs_le.2 ⟨?_, ?_⟩) <;> linarith [stepCutoff_nonneg R (τ x), stepCutoff_le_one R (τ x)]
  have h3 : ‖lpSymbol he γ hφ v‖ ≤ S * ‖lpSmul V hθ' v‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_lpSymbol (he := he) (γ := γ) hφ v, coeFn_lpSmul hθ' v] with x h1 h2
    rw [h1, h2]
    rcases le_or_gt (τ x) (R + 1) with h0 | h0
    · rw [hone x h0, one_smul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (((hb x).2 i).trans (le_abs_self b)) ((γ i).le_opNorm _) (norm_nonneg _)
        (abs_nonneg b)
    · simp only [hder x _ h0, zero_smul, Finset.sum_const_zero, norm_zero]
      positivity
  have h4 : ‖lpSmul V hφ v‖ ≤ |C| * (1 * ‖T J‖ + S * ‖lpSmul V hθ' v‖) := by
    have h5 := hC _ (h𝒥 (fun t => 1 - stepCutoff R t) hφ J hJ) (jetSmul_mem_supportedJets hφ
      (fun x hx => by
        filter_upwards [(isOpen_Iio.preimage hτ.contMDiff.continuous).mem_nhds
          (show τ x < R from (not_le.1 hx).trans_le (le_max_left _ _))] with y hy
        rw [stepCutoff_eq_one (le_of_lt hy), sub_self]) J)
    rw [jetValue_jetSmul, diracOperator_jetSmul hφ J (hB (fun t => 1 - stepCutoff R t) hφ
      (fun t ht => by rw [stepCutoff_eq_one (ht.trans (le_max_right _ _)), sub_self]) v)] at h5
    exact h5.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h2 h3)) (abs_nonneg C)))
  have h5 : v = lpSmul V hθ v + lpSmul V hφ v := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (lpSmul V hθ v) (lpSmul V hφ v), coeFn_lpSmul hθ v,
      coeFn_lpSmul hφ v] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, ← add_smul, add_sub_cancel, one_smul]
  have h6 : ‖v‖ ≤ ‖lpSmul V hθ' v‖ + |C| * (1 * ‖T J‖ + S * ‖lpSmul V hθ' v‖) := by
    refine (congrArg norm h5).trans_le ((norm_add_le _ _).trans (add_le_add h1 h4))
  refine (norm_le_diracOperator hτ hγ hN B J).trans ?_
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have hC0 := abs_nonneg C
  nlinarith [norm_nonneg (T J), norm_nonneg (lpSmul V hθ' v), mul_nonneg hC0 (norm_nonneg (T J)),
    mul_nonneg hC0 (norm_nonneg (lpSmul V hθ' v)),
    mul_nonneg (mul_nonneg hC0 hS) (norm_nonneg (T J)),
    mul_nonneg (mul_nonneg hC0 hS) (norm_nonneg (lpSmul V hθ' v))]

end FurtherProofs.PropertyP
