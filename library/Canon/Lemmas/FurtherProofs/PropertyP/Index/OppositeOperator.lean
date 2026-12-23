/-
Negative operators, and twisted functions for the opposite frame.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Negative
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.OppositeFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedSpaces
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ScalarTerm

/-!
# Negative operators on another space

An isometry of two Hilbert spaces which carries an operator to minus another one changes the sign of
the flow between two bounded perturbations.  Such isometries come from the opposite frame of a
manifold, for which the weak derivatives of a function change their signs.

## Main results

* `FurtherProofs.PropertyP.boundedFlow_neg_of_intertwines`: the flow of negative operators.
* `FurtherProofs.PropertyP.exists_jet_neg_frame`: functions of class `L²_1` for the opposite frame.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

section Hilbert

variable {X 𝓗 X' 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] [CompleteSpace 𝓗']
  {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗'} {K L : 𝓗 →L[ℝ] 𝓗}
  {K' L' : 𝓗' →L[ℝ] 𝓗'}

omit [CompleteSpace X] [CompleteSpace 𝓗] [CompleteSpace X'] [CompleteSpace 𝓗'] in
/-- Negative operators without kernel. -/
theorem injective_perturbed_neg (hT' : CompactResolvent j' T') (hi : Intertwines j (-T) j' T' U 0)
    (hK : ∀ v, K' (U v) = -U (K v)) (h : Function.Injective (perturbed j T K)) :
    Function.Injective (perturbed j' T' K') := by
  refine (injective_iff_map_eq_zero _).2 fun a' ha => ?_
  obtain ⟨a, h1⟩ := hi.inv a'
  obtain ⟨a'', h2, h3⟩ := hi.map a
  obtain rfl : a'' = a' := hT'.injective (h2.trans h1.symm)
  rw [perturbed_apply, h3, h1, hK, _root_.zero_apply, add_zero, _root_.neg_apply, map_neg,
    ← neg_add, neg_eq_zero, ← map_add, ← perturbed_apply] at ha
  have h4 := (injective_iff_map_eq_zero _).1 h a (U.map_eq_zero_iff.1 ha)
  refine hT'.injective ?_
  rw [h1, h4, map_zero, map_zero, map_zero]

/-- **The flow of negative operators** on another space. -/
theorem boundedFlow_neg_of_intertwines (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hi : Intertwines j (-T) j' T' U 0) (hK : ∀ v, K' (U v) = -U (K v))
    (hL : ∀ v, L' (U v) = -U (L v)) (hKs : K ∈ symmOps 𝓗) (hLs : L ∈ symmOps 𝓗)
    (hKs' : K' ∈ symmOps 𝓗') (hLs' : L' ∈ symmOps 𝓗')
    (hKi : Function.Injective (perturbed j T K)) (hLi : Function.Injective (perturbed j T L)) :
    boundedFlow j' T' K' L' = -boundedFlow j T K L := by
  have h1 : ∀ {K : 𝓗 →L[ℝ] 𝓗} {K' : 𝓗' →L[ℝ] 𝓗'}, (∀ v, K' (U v) = -U (K v)) →
      0 + conjOp U K' = -K := fun hK => ContinuousLinearMap.ext fun v => by
    rw [zero_add, conjOp_apply, hK, map_neg, U.symm_apply_apply, _root_.neg_apply]
  rw [← hi.boundedFlow_map (compactResolvent_neg hT) hT' hKs' hLs', h1 hK, h1 hL]
  exact MonopoleKnot.boundedFlow_neg hT hKs hLs
    ((CompactResolvent.eigenCount_singleton_zero hT.injective hKi).trans
      (CompactResolvent.eigenCount_singleton_zero hT.injective hLi).symm)

omit [CompleteSpace 𝓗] [CompleteSpace 𝓗'] in
theorem neg_smul_id_apply (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (δ : ℝ) (v : 𝓗) :
    (-δ • ContinuousLinearMap.id ℝ 𝓗') (U v) = -U ((δ • ContinuousLinearMap.id ℝ 𝓗) v) := by
  simp

end Hilbert

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N]
  {ι : Type*} [Fintype ι] {e e' : ι → (x : N) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
  (h : e' = fun i y => -e i y)
include h

/-- Weak derivatives along the opposite frame. -/
theorem isWeakFrameDeriv_neg_frame {i : ι} {f g : N → V} (hw : IsWeakFrameDeriv he i f g) :
    IsWeakFrameDeriv he' i f fun x => -g x := by
  have := FiniteDimensional.complete ℝ E
  subst h
  intro w hw1 hw2
  obtain ⟨h1, h2, h3⟩ := hw w hw1 hw2
  have h4 : ∀ x, (frameDeriv (fun i y => -e i y) i w x + frameDivergence he' i x * w x) • f x =
      -((frameDeriv e i w x + frameDivergence he i x * w x) • f x) := fun x => by
    simp only [frameDeriv_neg_frame, frameDivergence, structureFunction_neg_frame he he',
      Finset.sum_neg_distrib, neg_mul, ← neg_add, neg_smul]
  simp only [frameVolume_neg_frame he, h4, smul_neg, integral_neg, neg_neg]
  exact ⟨h1.neg, h2.neg, neg_eq_iff_eq_neg.2 h3⟩

/-- Twisted functions of class `L²_1` for the opposite frame. -/
theorem exists_jet_neg_frame {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} (J : ↥(twistedJets r V₀ he)) :
    ∃ J' : ↥(twistedJets r V₀ he'), (J'.1.1 : N → V × (ι → V)) =ᵐ[frameVolume e]
      fun x => ((J.1.1 x).1, fun i => -(J.1.1 x).2 i) := by
  have hv : frameVolume e' = frameVolume e := by rw [h, frameVolume_neg_frame he]
  let L : V × (ι → V) →L[ℝ] V × (ι → V) :=
    (ContinuousLinearMap.fst ℝ V (ι → V)).prod (-ContinuousLinearMap.snd ℝ V (ι → V))
  have hF : MemLp (L ∘ J.1.1) 2 (frameVolume e') := by
    rw [hv]
    exact L.comp_memLp' (Lp.memLp J.1.1)
  have hF' : (hF.toLp _ : N → V × (ι → V)) =ᵐ[frameVolume e'] L ∘ J.1.1 := hF.coeFn_toLp
  obtain ⟨j, hj, hjr⟩ := J.2
  refine ⟨⟨⟨hF.toLp _, fun i => ?_⟩, L ∘ j, hF'.trans ?_, fun x => ?_, fun g x => ?_⟩, ?_⟩
  · exact (isWeakFrameDeriv_neg_frame he he' h (J.1.2 i)).congr
      (hF'.mono fun x hx => (congrArg Prod.fst hx).symm)
      (hF'.mono fun x hx => (congrFun (congrArg Prod.snd hx) i).symm)
  · rw [hv]
    exact hj.mono fun x hx => congrArg L hx
  · have h1 := mem_jetSubspace.1 (hjr.mem x)
    exact mem_jetSubspace.2 ⟨h1.1, fun i => V₀.neg_mem (h1.2 i)⟩
  · show L (j (g • x)) = jetAction r g (L (j x))
    rw [hjr.smul]
    exact Prod.ext rfl (funext fun i => (map_neg (r g) _).symm)
  · exact hF'.filter_mono (congrArg ae hv).ge

end Frame

/-- Twisted functions do not depend on the name of the measure. -/
theorem exists_isometry_of_measure_eq {G X V : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    {μ ν : Measure X} (h : ν = μ) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V) :
    ∃ U : ↥(twistedLp r V₀ 2 μ) ≃ₗᵢ[ℝ] ↥(twistedLp r V₀ 2 ν), ∀ w, (U w).1 =ᵐ[μ] w.1 := by
  subst h
  exact ⟨.refl ℝ _, fun w => .rfl⟩

end FurtherProofs.PropertyP
