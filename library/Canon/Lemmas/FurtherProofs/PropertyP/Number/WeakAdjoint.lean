/-
Smoothness of continuous functions orthogonal to the range of an operator of Dirac type.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.SobolevEmbedding.Local
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.LocalRegularity

/-!
# Weak solutions of the adjoint equation

Let `∑ i, γ i (e i ψ) + B ψ` be an operator of Dirac type with smooth coefficients on a framed
manifold.  A continuous function orthogonal to its values on all smooth functions with compact
support is smooth: together with zero it is a weak solution of the double of the operator.

## Main result

* `FurtherProofs.PropertyP.IsDiracSymbol.contMDiff_of_integral_eq_zero`.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Weak solutions of the adjoint equation are smooth.** -/
theorem IsDiracSymbol.contMDiff_of_integral_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {γ : ι → V →L[ℝ] W} (hγ : IsDiracSymbol γ) {B : M → V →L[ℝ] W}
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B) {u : M → W} (hu : Continuous u)
    (h : ∀ ψ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ ψ → HasCompactSupport ψ →
      ∫ x, ⟪u x, ∑ i, γ i (frameDeriv e i ψ x) + B x (ψ x)⟫ ∂frameVolume e = 0) :
    ContMDiff I 𝓘(ℝ, W) ∞ u := fun p => by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  set c := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap
  set c' := (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap
  set fst : WithLp 2 (V × W) →L[ℝ] V := ContinuousLinearMap.fst ℝ V W ∘L c
  set snd : WithLp 2 (V × W) →L[ℝ] W := ContinuousLinearMap.snd ℝ V W ∘L c
  set inl : V →L[ℝ] WithLp 2 (V × W) := c' ∘L ContinuousLinearMap.inl ℝ V W
  set inr : W →L[ℝ] WithLp 2 (V × W) := c' ∘L ContinuousLinearMap.inr ℝ V W
  have hinl : ∀ v φ, ⟪inl v, φ⟫ = ⟪v, fst φ⟫ := fun v φ => by
    rw [WithLp.prod_inner_apply]
    exact (congrArg (⟪v, fst φ⟫ + ·) (inner_zero_left _)).trans (add_zero _)
  have hinr : ∀ w φ, ⟪inr w, φ⟫ = ⟪w, snd φ⟫ := fun w φ => by
    rw [WithLp.prod_inner_apply]
    exact (congrArg (· + ⟪w, snd φ⟫) (inner_zero_left _)).trans (zero_add _)
  obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff e hK
  obtain ⟨h₀, h1, h2⟩ := exists_contMDiffOn_ae_eq_of_weakSolution he (doubleSymbol_skew γ)
    (doubleSymbol_anticomm hγ) (isOpen_interior (s := K))
    (Z := fun x => inl ∘L AngularForm.adjointCLM (B x) ∘L snd)
    (contMDiffOn_const.clm_comp ((AngularForm.adjointCLM.contDiff.comp_contMDiff
      hB).contMDiffOn.clm_comp contMDiffOn_const)) (h := fun x => θ x • inr (u x))
    ((hθ.continuous.smul (inr.continuous.comp hu)).memLp_of_hasCompactSupport hθc.smul_right)
    fun φ hφ hφc hφK => by
      rw [← h (fun x => fst (φ x)) (fst.contMDiff.comp hφ) (hφc.comp_left (map_zero _))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · simp only [(hθ1 x (interior_subset (hφK hx))).1, one_smul]
        refine (congrArg₂ (· + ·) (hinr _ _)
          (hinl (ContinuousLinearMap.adjoint (B x) (u x)) (φ x))).trans ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ← inner_add_right, map_sum]
        refine congrArg (fun w => ⟪u x, w + B x (fst (φ x))⟫) (Finset.sum_congr rfl fun i _ => ?_)
        exact congrArg (γ i) (frameDeriv_clm_apply e i fst (hφ.mdifferentiableAt (by simp))).symm
      · have hx' : x ∉ tsupport fun x => fst (φ x) := fun h' =>
          hx (tsupport_comp_subset (map_zero fst) φ h')
        simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e _ hx,
          frameDeriv_eq_zero_of_notMem_tsupport e _ hx']
  have hp : p ∈ interior K := mem_interior_iff_mem_nhds.2 hpK
  have h3 : EqOn u (fun x => snd (h₀ x)) (interior K) := by
    refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) ?_ isOpen_interior hu.continuousOn
      (snd.continuous.comp_continuousOn h1.continuousOn)
    refine (ae_restrict_iff' isOpen_interior.measurableSet).2 ?_
    filter_upwards [h2] with x hx hxK
    rw [← hx hxK, (hθ1 x (interior_subset hxK)).1, one_smul]
    rfl
  exact (snd.contMDiff.comp_contMDiffOn h1).contMDiffAt (isOpen_interior.mem_nhds hp)
    |>.congr_of_eventuallyEq (h3.eventuallyEq_of_mem (isOpen_interior.mem_nhds hp))

end FurtherProofs.PropertyP
