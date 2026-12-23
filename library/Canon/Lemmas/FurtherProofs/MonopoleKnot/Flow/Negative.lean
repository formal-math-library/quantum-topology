/-
The flow of the negative operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeFlow
import Canon.Lemmas.SpectralFlow.Negation

/-!
# The flow of the negative operators

The flow between two bounded perturbations of a self-adjoint operator with compact resolvent is
minus the flow of the negative operators if the kernels at both ends have one dimension.  So a
field of isometries has the opposite flow for the opposite Clifford multiplication.

## Main results

* `FurtherProofs.MonopoleKnot.boundedFlow_neg`: the flow of the negative operators.
* `FurtherProofs.MonopoleKnot.gaugeFlow_neg`: the opposite Clifford multiplication.
-/

open Set MeasureTheory Manifold ContinuousLinearMap AffineMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent

section Abstract

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}

/-- The graph of the partially defined operator. -/
theorem mem_graph_toPMap (hj : Function.Injective j) {v w : 𝓗} :
    (v, w) ∈ (toPMap j T).graph ↔ ∃ a, j a = v ∧ T a = w := by
  rw [toPMap, Submodule.toLinearPMap_graph_eq]
  · simp [Prod.ext_iff]
  · rintro _ ⟨a, rfl⟩ ha
    obtain rfl : a = 0 := hj (by simpa using ha)
    simp

/-- The negative of the partially defined operator. -/
theorem toPMap_neg (hj : Function.Injective j) : toPMap j (-T) = -toPMap j T := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun p => ?_)
  obtain ⟨v, w⟩ := p
  rw [mem_graph_toPMap hj, LinearPMap.neg_graph, Submodule.mem_map]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨(j a, T a), (mem_graph_toPMap hj).2 ⟨a, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨v', w'⟩, h, h'⟩
    obtain ⟨a, rfl, rfl⟩ := (mem_graph_toPMap hj).1 h
    exact ⟨a, congrArg Prod.fst h', congrArg Prod.snd h'⟩

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- **The flow of the negative operators** is the negative flow if the kernels at both ends have
one dimension. -/
theorem boundedFlow_neg (hT : CompactResolvent j T) {K K' : 𝓗 →L[ℝ] 𝓗} (hK : K ∈ symmOps 𝓗)
    (hK' : K' ∈ symmOps 𝓗) (hker : eigenCount (toPMap j (perturbed j T K)) {0} =
      eigenCount (toPMap j (perturbed j T K')) {0}) :
    boundedFlow j (-T) (-K) (-K') = -boundedFlow j T K K' := by
  have h := (isSpectralFlow_segmentFlow (S := perturbed j T) (C := symmOps 𝓗) convex_symmOps
    (continuous_perturbed j T).continuousOn (fun p hp => compactResolvent_perturbed hT hp)
      hK hK').neg_family
  simp only [lineMap_apply_zero, lineMap_apply_one, hker, add_sub_cancel_right] at h
  refine segmentFlow_eq (n := -boundedFlow j T K K') (h.congr_family fun t _ => ?_)
  rw [← toPMap_neg hT.injective]
  congr 1
  refine ContinuousLinearMap.ext fun a => ?_
  simp only [perturbed_apply, lineMap_apply_module, _root_.neg_apply, _root_.add_apply,
    _root_.smul_apply, smul_neg]
  abel

end Abstract

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {A : M → Matrix (Fin 3) (Fin 3) ℝ}
  {σ σ' : Fin 3 → F →L[ℝ] F} {G G' : M → F →L[ℝ] F}

/-- **The negative Clifford multiplication has the negative flow.** -/
theorem gaugeFlow_neg (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsFrameChange (I := I) A) (hσ' : ∀ a, σ' a = -σ a) (h : IsGaugeField (I := I) σ G G')
    (h' : IsGaugeField (I := I) σ' G G') : gaugeFlow he hA h' = -gaugeFlow he hA h := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he hA
  have hi := intertwines_fieldIsometry hσ he hA h
  have hd : ∀ x, diracAt he σ' A x = -diracAt he σ A x := fun x =>
    ContinuousLinearMap.ext fun p => by
      obtain ⟨p, d⟩ := p
      simp only [diracAt_apply, halfDivergence, hσ', _root_.neg_apply, smul_neg,
        Finset.sum_neg_distrib, neg_add_rev]
      abel
  have hT : diracL he σ' A hA = -diracL he σ A hA := ContinuousLinearMap.ext fun J => Lp.ext <| by
    filter_upwards [coeFn_diracL (σ := σ') he hA J, coeFn_diracL (σ := σ) he hA J,
      Lp.coeFn_neg (diracL he σ A hA J)] with x h1 h2 h3
    rw [h1, hd, _root_.neg_apply, ← h2]
    exact h3.symm
  have hK : gaugeTerm he hA h' = -gaugeTerm he hA h := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_gaugeTerm he hA h' f, coeFn_gaugeTerm he hA h f,
      Lp.coeFn_neg (gaugeTerm he hA h f)] with x h1 h2 h3
    rw [h1, _root_.neg_apply, h3, Pi.neg_apply, h2]
    simp [gaugeTermAt, hσ']
  have key := boundedFlow_neg hcr zero_mem_symmOps (hi.mem_symmOps hcr hcr)
    ((congrArg (fun T => eigenCount (toPMap _ T) {0}) (perturbed_zero _ _)).trans
      (hi.eigenCount_zero hcr.injective hcr.injective))
  rw [neg_zero] at key
  rw [gaugeFlow, gaugeFlow, hT, hK, key]

end FurtherProofs.MonopoleKnot

end
