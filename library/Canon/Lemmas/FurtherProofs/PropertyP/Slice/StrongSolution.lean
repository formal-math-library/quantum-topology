/-
Square integrable weak solutions of systems of Dirac type on complete framed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakSolution

/-!
# Weak solutions of class `L²`

On a framed manifold with a proper function with bounded derivatives and bounded structure
functions, a square integrable function which solves a system of Dirac type with square integrable
right side in the weak sense is of class `L²_1`.

## Main result

* `FurtherProofs.PropertyP.IsWeakSolution.exists_jet`: weak solutions are solutions.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W}

/-- **Square integrable weak solutions are of class `L²_1`.** -/
theorem IsWeakSolution.exists_jet {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {f : M → V} {h : M → W}
    (hfh : IsWeakSolution he γ f h) (hf : MemLp f 2 (frameVolume e))
    (hh : MemLp h 2 (frameVolume e)) :
    ∃ J : ↥(frameSobolevJets V he), jetValue he V J =ᵐ[frameVolume e] f ∧
      diracOperator he γ 0 J =ᵐ[frameVolume e] h := by
  have hweak : ∀ K, ⟪hf.toLp f, formalAdjoint hN γ 0 K⟫ = ⟪hh.toLp h, jetValue he W K⟫ := by
    refine hτ.induction_on_smooth (isClosed_eq (continuous_const.inner
      (formalAdjoint hN γ 0).continuous) (continuous_const.inner (jetValue he W).continuous))
      fun K ψ hψ hψc hK => ?_
    have h1 : ⟪hh.toLp h, jetValue he W K⟫ = ∫ x, ⟪h x, ψ x⟫ ∂frameVolume e := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp, coeFn_jetValue he K, hK] with x h1 h2 h3
      rw [h1, h2, h3]
    rw [h1, hfh ψ hψ hψc, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, coeFn_formalAdjoint (γ := γ) (B := 0) hN K, hK,
      Lp.coeFn_zero V 2 (frameVolume e)] with x h2 h3 h4 h5
    rw [h2, h3, h4, map_zero, _root_.zero_apply, h5, Pi.zero_apply, zero_sub, inner_neg_right,
      inner_sum]
    simp only [ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨J, hJ, -⟩ := exists_jet_of_weakSolution hτ hγ.adjoint hN hweak
  refine ⟨J, hJ ▸ hf.coeFn_toLp, ?_⟩
  have h2 : diracOperator he γ 0 J - hh.toLp h = 0 :=
    eq_zero_of_forall_inner_jetValue he fun K => by
      rw [inner_sub_left, inner_diracOperator hτ hN, hJ, hweak, sub_self]
  rw [sub_eq_zero.1 h2]
  exact hh.coeFn_toLp

end FurtherProofs.PropertyP
