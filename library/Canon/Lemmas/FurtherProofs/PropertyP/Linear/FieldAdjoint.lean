/-
The formal adjoint of an operator of Dirac type whose part of order zero is a field.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField.Core

/-!
# The formal adjoint of a differential operator on twisted functions

If the part of order zero of an operator on twisted functions is multiplication by a field of linear
maps which respects the orthogonal complements of the subspaces of values, the formal adjoint is a
differential operator too, and its part of order zero is the adjoint field minus the divergences.

## Main results

* `FurtherProofs.PropertyP.IsTwistedField.adjoint_of_starProjection`: the adjoint field.
* `FurtherProofs.PropertyP.coe_twistedAdjoint_twistedField`: the formal adjoint.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory
open SeibergWitten (jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M G : Type*} [Group G] [MulAction G M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {A : M → V →L[ℝ] W}

/-- **The adjoint of a twisted field** which commutes with the projections onto the subspaces. -/
theorem IsTwistedField.adjoint_of_starProjection (h : IsTwistedField A r V₀ s W₀)
    (hr : IsIsometricAction r V₀) (hs : IsIsometricAction s W₀)
    (h₀ : ∀ x v, A x (V₀.starProjection v) = W₀.starProjection (A x v)) :
    IsTwistedField (fun x => ContinuousLinearMap.adjoint (A x)) s W₀ r V₀ :=
  h.adjoint hr hs fun x w hw => by
    rw [← V₀.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro v hv
    have h1 : V₀.starProjection v = 0 := V₀.starProjection_apply_eq_zero_iff.2 hv
    have h2 : A x v ∈ W₀ᗮ := W₀.starProjection_apply_eq_zero_iff.1 (by rw [← h₀, h1, map_zero])
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal' _ _).1 h2 w hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {γ : ι → V →L[ℝ] W} {q : G → ℍ[ℝ]} {N : ℝ} {he : IsLocalFrameOn I E ∞ e univ}

/-- **The formal adjoint of a differential operator** on twisted functions. -/
theorem coe_twistedAdjoint_twistedField (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA : MemLp A ∞ (frameVolume e))
    (hAt : IsTwistedField A r V₀ s W₀)
    (hAt' : IsTwistedField (fun x => ContinuousLinearMap.adjoint (A x)) s W₀ r V₀)
    (K : TwistedJets s W₀ he) :
    (twistedAdjoint ht h hN (twistedField (frameVolume e) A hA hAt) K).1 =
      diracOperator he (fun i => -ContinuousLinearMap.adjoint (γ i))
        (fieldMulL (frameVolume e) (fun x => ContinuousLinearMap.adjoint (A x) -
          ∑ i, frameDivergence he i x • ContinuousLinearMap.adjoint (γ i))
            ((memLp_top_adjoint hA).sub (memLp_top_divergence hN γ))) K.1 := by
  refine (coe_twistedOperator ht h.adjoint K).trans
    (Eq.trans (congrArg (diracOperator he _ 0 K.1 + ·) ?_) (diracOperator_eq_add K.1).symm)
  rw [adjoint_twistedField hA hAt hAt']
  set f := jetValue he W K.1
  show fieldMulL (frameVolume e) _ (memLp_top_adjoint hA) f -
    fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ) f = _
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (fieldMulL (frameVolume e) _ (memLp_top_adjoint hA) f)
      (fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ) f),
    coeFn_fieldMulL (memLp_top_adjoint hA) f, coeFn_fieldMulL (memLp_top_divergence hN γ) f,
    coeFn_fieldMulL ((memLp_top_adjoint hA).sub (memLp_top_divergence hN γ)) f] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3]
  exact h4.symm

end FurtherProofs.PropertyP
