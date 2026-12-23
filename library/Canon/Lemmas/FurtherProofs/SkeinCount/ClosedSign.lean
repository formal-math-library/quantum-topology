/-
The signs of closed curves with a complex linear normal operator.
-/
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.FurtherProofs.SkeinCount.NormalSpaces
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# The signs of closed curves

## Main results

* `SkeinCount.hasSign_of_boundary_eq_empty`: a closed curve with a complex linear and bijective
  normal operator has the sign `1`.
-/

open Manifold Set SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}
  {I : S → E →L[ℝ] E}

/-- When the normal operator commutes with the rotation on a normal field, the deformation is
constant there. -/
theorem normalOperator_eq_zero_of_comm (hI : IsNormalRotation J u I) {w : S → E}
    (hw : normalOperator J u I 0 (fun p => I p (w p)) =
      fun p => (I p).comp (normalOperator J u I 0 w p)) (r : ℝ) :
    normalOperator J u I 0 w = normalOperator J u I r w := by
  ext p v
  have h1 : normalOperator J u I 0 (fun q => I q (w q)) p v = I p (normalOperator J u I 0 w p v) :=
    congrArg (fun f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E => f p v) hw
  have h2 : ∀ w' : S → E, normalOperator J u I 0 w' p v =
      -I p (I p (linearisedEquation J u w' p v)) := fun w' => by simp [normalOperator]
  have h3 := congrArg (I p) h1
  rw [h2, map_neg, (hI.2 p _).2.1, neg_neg, h2, map_neg, map_neg, (hI.2 p _).2.1, neg_neg] at h3
  rw [h2]
  simp only [normalOperator, neg_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    map_add, map_smul, h3]
  module

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}

/-- **Closed curves.** A closed curve with a complex linear and bijective normal operator has the
sign `1`. -/
theorem hasSign_of_boundary_eq_empty [FiniteDimensional ℝ E] [BorderedRiemannSurface S]
    [CompactSpace S] [ConnectedSpace M] {p₀ : OrientedFrameBundle o} {η : SymplecticForm 𝓘(ℝ, E) X}
    (hJ : IsAlmostComplexStructure J) (hη : η.IsTamed J) (hi : η.IsLagrangianEmbedding (𝓡 3) i)
    (s : SpinStructureB o p₀) (hS : (𝓡∂ 2).boundary S = ∅)
    (hu : ∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hI : IsNormalRotation J u I) {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
    (hA : IsAdapted J u i I f)
    (hD : ∀ w ∈ normalSections u i I, normalOperator J u I 0 (fun p => I p (w p)) =
      fun p => (I p).comp (normalOperator J u I 0 w p))
    (hb : ∀ g ∈ normalForms J u I, ∃! w, w ∈ normalSections u i I ∧
      normalOperator J u I 0 w = g) : HasSign J u i s 1 := by
  have : IsEmpty ((𝓡∂ 2).boundary S) := isEmpty_coe_sort.2 hS
  obtain ⟨e, he, -⟩ := id hA.2.2
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u := fun p => (contMDiff_field_iff.1 he p).1
  obtain ⟨U0, hU⟩ := exists_normalSections_eq (I := I) (i := i) hs fun p hp =>
    isEmptyElim (⟨p, hp⟩ : (𝓡∂ 2).boundary S)
  obtain ⟨T0, hT⟩ := exists_normalForms_eq (J := J) (I := I) hs
  have hlin := isLinearMap_normalOperator (J := J) hI.1 (U0 := U0)
    (fun w hw => (hU ▸ hw : w ∈ normalSections u i I).1)
  have hc : ∀ r, (noBorder : Border (S → E) _).IsFraming (normalOperator J u I r) U0 T0
      (pointForms S E) := fun r => isFraming_noBorder_iff.2 fun g hg => by
    rw [hU]
    rw [hT] at hg
    obtain ⟨w, hw, h1⟩ := hb g hg
    refine ⟨w, ⟨hw.1, (normalOperator_eq_zero_of_comm hI (hD w hw.1) r).symm.trans hw.2⟩,
      fun w' hw' => h1 w' ⟨hw'.1, (normalOperator_eq_zero_of_comm hI (hD w' hw'.1) r).trans hw'.2⟩⟩
  refine ⟨fun p => -(I p).comp (I p), hJ, ⟨η, hη, hi⟩, inferInstance, hu, I, f, noBorder,
    fun _ => (neg_neg _).symm, hI, ⟨isEmptyElim, fun γ => isEmptyElim (γ 1)⟩, hA, ?_, ?_⟩
  · rw [← hU, ← hT]
    exact isComplexFraming_noBorder (hc 1)
  · rw [← hU, ← hT]
    have h1 := FarFloer.Taubes.transportSign_const (hlin 0) (hc 0) (b := noBorder)
    rw [relSign_self (hc 0) U0.zero_mem T0.zero_mem (hlin 0).map_zero] at h1
    exact FloerAnalysis.Orientation.transportSign_congr (fun r _ w hw =>
      normalOperator_eq_zero_of_comm hI (hD w (hU ▸ hw)) r) h1

end SkeinCount
