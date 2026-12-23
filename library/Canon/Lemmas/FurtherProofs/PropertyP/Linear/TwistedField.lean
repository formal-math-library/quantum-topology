/-
Operators of Dirac type on twisted functions whose part of order zero is a field of linear maps.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField.Core
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator

/-!
# Operators of Dirac type with a field of order zero

The adjoint of multiplication by a field of linear maps is multiplication by the adjoint field.  So
the formal adjoint of an operator of Dirac type on twisted functions whose part of order zero is a
field acts on jets by the formula for smooth functions.

## Main results

* `FurtherProofs.PropertyP.adjoint_twistedField`: the adjoint of multiplication of twisted
  functions by a field.
* `FurtherProofs.PropertyP.coeFn_twistedOperator`: the values of the operator.
* `FurtherProofs.PropertyP.coeFn_twistedAdjoint`: the values of its formal adjoint.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable {M : Type*} {G : Type*} [Group G] [MulAction G M] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {A : M → V →L[ℝ] W}

/-- The adjoint field is compatible with the actions. -/
theorem IsTwistedField.adjoint (h : IsTwistedField A r V₀ s W₀) (hr : IsIsometricAction r V₀)
    (hs : IsIsometricAction s W₀)
    (hm : ∀ x, ∀ w ∈ W₀, ContinuousLinearMap.adjoint (A x) w ∈ V₀) :
    IsTwistedField (fun x => ContinuousLinearMap.adjoint (A x)) s W₀ r V₀ where
  mem := hm
  smul g x w := ext_inner_right ℝ fun v => by
    have h1 : r g (r g⁻¹ v) = v := by simpa using hr.inv_apply_apply g⁻¹ v
    have h2 := h.smul g x (r g⁻¹ v)
    rw [h1] at h2
    rw [ContinuousLinearMap.adjoint_inner_left, h2, hs.inner_map_left, hs.inv_apply_apply,
      hr.inner_map_left, ContinuousLinearMap.adjoint_inner_left]

/-- The adjoint of multiplication of twisted functions by a field. -/
theorem adjoint_twistedField [MeasurableSpace M] {μ : Measure M} (hA : MemLp A ∞ μ)
    (h : IsTwistedField A r V₀ s W₀)
    (h' : IsTwistedField (fun x => ContinuousLinearMap.adjoint (A x)) s W₀ r V₀) :
    ContinuousLinearMap.adjoint (twistedField μ A hA h) =
      twistedField μ _ (memLp_top_adjoint hA) h' := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f => ?_).symm
  have h1 := ContinuousLinearMap.adjoint_inner_left (fieldMulL μ A hA) f.1 g.1
  rw [adjoint_fieldMulL] at h1
  exact h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {γ : ι → V →L[ℝ] W} {he : IsLocalFrameOn I E ∞ e univ}

/-- **The values of an operator of Dirac type** whose part of order zero is a field. -/
theorem coeFn_twistedOperator (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (hA : MemLp A ∞ (frameVolume e)) (hA' : IsTwistedField A r V₀ s W₀) (J : TwistedJets r V₀ he) :
    (twistedOperator ht h he (twistedField (frameVolume e) A hA hA') J).1 =ᵐ[frameVolume e]
      fun x => ∑ k, γ k ((J.1.1 x).2 k) + A x (J.1.1 x).1 := by
  have h1 : (twistedOperator ht h he (twistedField (frameVolume e) A hA hA') J).1 =
      diracOperator he γ 0 J.1 + fieldMulL (frameVolume e) A hA (jetValue he V J.1) :=
    coe_twistedOperator ht h J
  rw [h1]
  filter_upwards [Lp.coeFn_add (diracOperator he γ 0 J.1) (fieldMulL (frameVolume e) A hA
    (jetValue he V J.1)), coeFn_diracOperator_zero (γ := γ) J.1, coeFn_jetValue he J.1,
    coeFn_fieldMulL hA (jetValue he V J.1)] with x h2 h3 h4 h5
  rw [h2, Pi.add_apply, h3, h5, h4]

/-- **The values of the formal adjoint** of an operator whose part of order zero is a field. -/
theorem coeFn_twistedAdjoint (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA : MemLp A ∞ (frameVolume e))
    (hA' : IsTwistedField A r V₀ s W₀)
    (hm : ∀ x, ∀ w ∈ W₀, ContinuousLinearMap.adjoint (A x) w ∈ V₀) (K : TwistedJets s W₀ he) :
    (twistedAdjoint ht h hN (twistedField (frameVolume e) A hA hA') K).1 =ᵐ[frameVolume e]
      fun x => ∑ k, -ContinuousLinearMap.adjoint (γ k) ((K.1.1 x).2 k) +
        (ContinuousLinearMap.adjoint (A x) - ∑ k, frameDivergence he k x •
          ContinuousLinearMap.adjoint (γ k)) (K.1.1 x).1 := by
  have h1 : (twistedAdjoint ht h hN (twistedField (frameVolume e) A hA hA') K).1 =
      diracOperator he (fun i => -ContinuousLinearMap.adjoint (γ i)) 0 K.1 +
        (fieldMulL (frameVolume e) _ (memLp_top_adjoint hA) (jetValue he W K.1) -
          fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ) (jetValue he W K.1)) := by
    rw [twistedAdjoint, coe_twistedOperator, adjoint_twistedField hA hA'
      (hA'.adjoint h.source h.target hm)]
    rfl
  rw [h1]
  set D := diracOperator he (fun i => -ContinuousLinearMap.adjoint (γ i)) 0 K.1
  set F := fieldMulL (frameVolume e) _ (memLp_top_adjoint hA) (jetValue he W K.1)
  set F' := fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ) (jetValue he W K.1)
  filter_upwards [Lp.coeFn_add D (F - F'), Lp.coeFn_sub F F',
    coeFn_diracOperator_zero (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) K.1,
    coeFn_jetValue he K.1, coeFn_fieldMulL (memLp_top_adjoint hA) (jetValue he W K.1),
    coeFn_fieldMulL (memLp_top_divergence hN γ) (jetValue he W K.1)] with x h2 h3 h4 h5 h6 h7
  rw [h2, Pi.add_apply, h4, h3, Pi.sub_apply, h6, h7, h5]
  rfl

end FurtherProofs.PropertyP
