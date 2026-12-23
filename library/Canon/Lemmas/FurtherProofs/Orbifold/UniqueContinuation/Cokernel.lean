/-
The adjoint equation for sections orthogonal to the range of an operator over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Cokernel
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Leaves
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField.Core

/-!
# Cokernels over orbifolds

On a complete orbifold consider an operator of Dirac type whose part of order zero is the sum of a
smooth field and of an operator which need not be local.  The square integrable sections orthogonal
to its range solve the adjoint equation, whose terms see the same sets.  The field is smooth on the
cover of the orbifold.

## Main result

* `FurtherProofs.Orbifold.IsParallelSymbol.exists_isSolutionAlong`: the adjoint equation.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol coeFn_lpSmul inner_lpSmul lpSmul norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot.MetricBundle (isSmoothAt_adjoint isSmoothAt_iff)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}
  {Y : M → V →L[ℝ] W} {S : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Multiplication by a field commutes with functions. -/
theorem MetricFrame.fieldMulL_lpSmul {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ)
    (hY : MemLp Y ∞ T.volume) (f : Lp V 2 T.volume) :
    fieldMulL T.volume Y hY (lpSmul V hθ f) = lpSmul W hθ (fieldMulL T.volume Y hY f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hY (lpSmul V hθ f), coeFn_lpSmul hθ f, coeFn_fieldMulL hY f,
    coeFn_lpSmul hθ (fieldMulL T.volume Y hY f)] with x h1 h2 h3 h4
  rw [h1, h2, h4, h3, map_smul]

variable [I.Boundaryless] [T2Space M]
  (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) {τ : M → ℝ} (hτ : T.IsExhaustion τ)
  {R : ℝ} (hR : F'.IsCurvatureBound R) (hY : MemLp Y ∞ T.volume) {p : Lp W 2 T.volume}
  (hp : ∀ K, ⟪p, F.diracOperator γ (fieldMulL T.volume Y hY + S) K⟫ = 0)
include h hγ hτ hR hp

/-- The sections orthogonal to the range are of class `L²_1` and solve the adjoint equation.  Its
term `S` vanishes where it vanishes in the equation, and it commutes with the same functions. -/
private theorem IsParallelSymbol.exists_jet_of_inner_eq_zero : ∃ K : F'.jets, F'.jetValue K = p ∧
    (∀ U, IsOpen U → (∀ (K : F.jets) (u : M → V), F.IsJet K.1 u → HasCompactSupport u →
        tsupport u ⊆ U → S (F.jetValue K) = 0) → ∀ᵐ x ∂T.volume, x ∈ U →
      ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (F'.jetGradient K x i) +
        ContinuousLinearMap.adjoint (Y x) (F'.jetValue K x) = 0) ∧
    ∃ C : ℝ, ∀ θ (hθ : T.IsBoundedCutoff θ), (∀ f, S (lpSmul V hθ f) = lpSmul W hθ (S f)) →
      ∫ x, ‖θ x • ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (F'.jetGradient K x i)‖ ^ 2 ∂T.volume ≤
        C * ∫ x, ‖θ x • F'.jetValue K x‖ ^ 2 ∂T.volume := by
  obtain ⟨K, rfl, hK⟩ := h.exists_jet_of_weakSolution hγ hτ hR (q := 0)
    fun K => (hp K).trans (inner_zero_left _).symm
  set B := ContinuousLinearMap.adjoint (fieldMulL T.volume Y hY + S)
  have h1 : ∀ᵐ x ∂T.volume, ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (F'.jetGradient K x i) =
      -B (F'.jetValue K) x := by
    have h1 : F'.diracOperator (fun i => -ContinuousLinearMap.adjoint (γ i)) 0 K =
        -B (F'.jetValue K) := by
      rw [MetricBundle.formalAdjoint, MetricBundle.diracOperator_eq_add] at hK
      exact eq_neg_of_add_eq_zero_left hK
    have h2 := MetricBundle.coeFn_diracOperator_zero
      (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) K
    rw [h1] at h2
    filter_upwards [h2, Lp.coeFn_neg (B (F'.jetValue K))] with x h3 h4
    rw [← h3, h4, Pi.neg_apply]
  refine ⟨K, rfl, fun U hU hS => ?_, ‖B‖ ^ 2, fun θ hθ hS => ?_⟩
  · have h2 : ∀ᵐ x ∂T.volume, x ∈ U → ContinuousLinearMap.adjoint S (F'.jetValue K) x = 0 := by
      refine MetricBundle.ae_eq_zero_of_integral_inner (F := F) hU (((Lp.memLp
        (ContinuousLinearMap.adjoint S _)).locallyIntegrable one_le_two).locallyIntegrableOn _)
          fun b hb hbc hbU => ?_
      obtain ⟨K', hK'⟩ := hb.exists_isJet hbc
      have h3 : ⟪ContinuousLinearMap.adjoint S (F'.jetValue K), F.jetValue K'⟫ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left, hS K' b hK' hbc hbU, inner_zero_right]
      rw [← h3, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hK'.fst_ae_eq] with x hx
      exact congrArg _ hx.symm
    have h3 : B (F'.jetValue K) = fieldMulL T.volume _ (PropertyP.memLp_top_adjoint hY)
        (F'.jetValue K) + ContinuousLinearMap.adjoint S (F'.jetValue K) := by
      rw [← PropertyP.adjoint_fieldMulL, ← _root_.add_apply, ← map_add]
    filter_upwards [h1, h2,
      Lp.coeFn_add (fieldMulL T.volume _ (PropertyP.memLp_top_adjoint hY) (F'.jetValue K))
        (ContinuousLinearMap.adjoint S (F'.jetValue K)),
      coeFn_fieldMulL (PropertyP.memLp_top_adjoint hY) (F'.jetValue K)] with x h4 h5 h6 h7 hx
    rw [h4, h3, h6, Pi.add_apply, h5 hx, h7, add_zero, neg_add_cancel]
  · have h2 : B (lpSmul W hθ (F'.jetValue K)) = lpSmul V hθ (B (F'.jetValue K)) :=
      ext_inner_right ℝ fun g => by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_lpSmul, inner_lpSmul,
          ContinuousLinearMap.adjoint_inner_left, _root_.add_apply, _root_.add_apply,
          T.fieldMulL_lpSmul, hS, map_add]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (lpSmul W hθ (F'.jetValue K))) 2
    rw [h2, mul_pow, norm_sq_eq_integral (coeFn_lpSmul hθ _),
      norm_sq_eq_integral (coeFn_lpSmul hθ _)] at h3
    refine (integral_congr_ae ?_).trans_le h3
    filter_upwards [h1] with x h4
    rw [h4, smul_neg, norm_neg]

/-- **The sections orthogonal to the range** solve the adjoint equation, whose terms see the same
sets. -/
theorem IsParallelSymbol.exists_isSolutionAlong
    (hY' : ∀ u, F.cover.IsSmooth u → F'.cover.IsSmooth fun y => Y (proj y) (u y)) {Z : M → Set M}
    (hS : ∀ U, IsOpen U → (∀ x, Disjoint (Z x) U) → ∀ (K : F.jets) (u : M → V), F.IsJet K.1 u →
      HasCompactSupport u → tsupport u ⊆ U → S (F.jetValue K) = 0)
    (hS' : ∀ θ (hθ : T.IsBoundedCutoff θ), (∀ x, ∀ y ∈ Z x, θ y = θ x) →
      ∀ f, S (lpSmul V hθ f) = lpSmul W hθ (S f)) :
    ∃ g, F'.IsSolutionAlong F (fun i => -ContinuousLinearMap.adjoint (γ i)) Z p g := by
  obtain ⟨K, rfl, h1, C, h2⟩ := h.exists_jet_of_inner_eq_zero hγ hτ hR hY hp
  refine ⟨_, MetricBundle.isLocalJet_jet K, ⟨fun x => ContinuousLinearMap.adjoint (Y x),
    fun k q y hy => ?_, fun U hU hZ => h1 U hU (hS U hU hZ)⟩,
    C, fun θ hθ hZ => h2 θ hθ (hS' θ hθ hZ)⟩
  have h3 : F'.cover.IsSmoothAt (fun z => (F'.cover.turn k z).symm q) y :=
    (isSmoothAt_iff hy).2 (contMDiffAt_const.congr_of_eventuallyEq
      (.of_forall fun z => (F'.cover.turn k z).apply_symm_apply q))
  exact ((isSmoothAt_iff hy).1 (isSmoothAt_adjoint hY' h3)).contMDiffWithinAt

end FurtherProofs.Orbifold
