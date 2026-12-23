/-
The spectral flow of the shifts of an operator over a closed manifold.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Solvable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OrderZero
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.FlowJump

/-!
# The flow across the kernel

Let `H` be an operator of Dirac type on the smooth sections over a closed manifold.  The closure of
`H` has no further elements in its kernel.  So the spectral flow from `H - δ` to `H + δ` is the
dimension of the kernel of `H`, for each small positive number `δ`.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.finrank_ker_diracOperator`: the kernel of the
  closure.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_boundedFlow_eq_finrank_ker`: the flow.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FarTopology.InstantonClosed (boundedFlow zero_mem_symmOps perturbed_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The flow across the kernel of an operator with compact resolvent. -/
private theorem exists_boundedFlow_eq_finrank_ker {X 𝓗 : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗} (hT : SpectralFlow.CompactResolvent j T) :
    ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ,
      boundedFlow j T (-δ • ContinuousLinearMap.id ℝ 𝓗) (δ • ContinuousLinearMap.id ℝ 𝓗) =
        finrank ℝ (LinearMap.ker T.toLinearMap) := by
  have h0 : PropertyP.Reduces j T (ContinuousLinearMap.id ℝ 𝓗) :=
    ⟨fun _ => rfl, fun _ _ => rfl, fun a => ⟨a, rfl, rfl⟩⟩
  obtain ⟨μ, hμ, h1⟩ := h0.exists_boundedFlow_eq_finrank hT
  refine ⟨μ, hμ, fun δ hδ => ?_⟩
  obtain ⟨ε, hε, h2⟩ := h1 δ hδ
  obtain ⟨-, -, h3⟩ := h2 0 zero_mem_symmOps (norm_zero.trans_le hε.le)
  rw [zero_sub, ← neg_smul, ← add_smul, two_mul, neg_add_cancel_left,
    inf_eq_left.2 fun _ _ => sub_self _] at h3
  exact h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}

namespace IsParallelSymbol

variable (h : IsParallelSymbol F F β)

/-- The part of order zero of a shift. -/
theorem isExtension_add_smul (s : ℝ) :
    IsExtension β (s • ContinuousLinearMap.id ℝ _) (h.operator + s • LinearMap.id) := by
  intro J v hJ
  rw [F.diracOperator_eq_add]
  filter_upwards [Lp.coeFn_add (F.diracOperator β 0 J) (s • F.jetValue J),
    hJ.coeFn_diracOperator β, Lp.coeFn_smul s (F.jetValue J), hJ.fst_ae_eq] with y h1 h2 h3 h4
  refine h1.trans ?_
  rw [Pi.add_apply, h2, h3, Pi.smul_apply]
  exact congrArg₂ (· + ·) (h.operator_apply v y).symm (congrArg (s • ·) h4)

variable (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
include hs hcl

/-- **The kernel of the closure** consists of smooth sections. -/
theorem finrank_ker_diracOperator :
    finrank ℝ (LinearMap.ker (F.diracOperator β 0).toLinearMap) =
      finrank ℝ (LinearMap.ker h.operator) := by
  have hT := h.compactResolvent (isDiracSymbol_of_skew hs hcl) hs (B := 0) fun f g => by simp
  obtain ⟨_, _, h1⟩ := h.exists_isDirac hs hcl (h.isSymmetric_operator hs) (Y := 0)
    fun _ _ => (add_zero _).symm
  have hH := h1.solvableOperator
  have h2 (v : SmoothSection F) :
      F.diracOperator β 0 v.jet = SmoothSection.toLp F (h.operator v) := by
    have h3 := (h.isExtension_add_smul 0).perturbed_jet v
    simpa [perturbed_apply] using h3
  set K := LinearMap.ker h.operator
  have hK : FiniteDimensional ℝ K := by
    have h3 := hH.finiteDimensional_ker_sub 0
    rwa [zero_smul, sub_zero] at h3
  suffices h3 : (LinearMap.ker (F.diracOperator β 0).toLinearMap).map F.jetValue.toLinearMap =
      K.map (SmoothSection.toLp F).toLinearMap by
    rw [(Submodule.equivMapOfInjective _ F.injective_jetValue _).finrank_eq, h3]
    exact (Submodule.equivMapOfInjective _ (SmoothSection.toLp F).injective _).finrank_eq.symm
  refine le_antisymm ?_ ?_
  · rintro _ ⟨J, hJ, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, q, hq, hq'⟩ :=
      (K.map (SmoothSection.toLp F).toLinearMap).exists_add_mem_mem_orthogonal (F.jetValue J)
    have h3 : q = F.jetValue (J - v.jet) := by
      rw [map_sub, hq', v.jetValue_jet]
      exact (add_sub_cancel_left _ _).symm
    have h4 : F.diracOperator β 0 (J - v.jet) = 0 := by
      rw [map_sub, h2, LinearMap.mem_ker.1 hv, map_zero, sub_zero]
      exact hJ
    refine ⟨v, hv, (add_zero _).symm.trans (Eq.trans (congrArg _ (Eq.symm ?_)) hq'.symm)⟩
    refine (SmoothSection.denseRange_toLp (F := F)).eq_zero_of_inner_left ℝ fun w => ?_
    obtain ⟨w₀, h5, w₁, h6, rfl⟩ := K.exists_add_mem_mem_orthogonal w
    obtain ⟨u, hu, -⟩ := hH.exists_apply_sub_eq 0 (f := w₁) fun z hz =>
      Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_ker.2 (hz.trans (zero_smul ℝ z))) h6
    rw [zero_smul, sub_zero] at hu
    have h7 : ⟪q, SmoothSection.toLp F w₀⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem h5) hq
    rw [map_add, inner_add_right, h7, zero_add, ← hu, ← h2, h3, ← hT.symm, h4, inner_zero_left]
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v.jet, (h2 v).trans (by rw [LinearMap.mem_ker.1 hv, map_zero]), v.jetValue_jet⟩

/-- **The flow across the kernel** is its dimension. -/
theorem exists_boundedFlow_eq_finrank_ker : ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ,
    boundedFlow F.jetValue (F.diracOperator β 0) (-δ • ContinuousLinearMap.id ℝ _)
      (δ • ContinuousLinearMap.id ℝ _) = finrank ℝ (LinearMap.ker h.operator) := by
  rw [← h.finrank_ker_diracOperator hs hcl]
  exact InstantonKnot.exists_boundedFlow_eq_finrank_ker
    (h.compactResolvent (isDiracSymbol_of_skew hs hcl) hs (B := 0) fun f g => by simp)

end IsParallelSymbol

end FurtherProofs.InstantonKnot
