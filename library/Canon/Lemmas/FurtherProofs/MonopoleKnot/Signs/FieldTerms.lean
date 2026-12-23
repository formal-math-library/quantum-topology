/-
Multiplication of triples over a slice with fields of linear maps.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels

/-!
# Fields of linear maps as terms

A continuous field of linear maps acts on the square integrable triples over a slice.  This is a
term of order zero for the linearised monopole equations over the cylinder.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.sliceLp`: square integrable triples as functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.fieldTerm`: multiplication with a field.
-/

open FarTopology.InstantonClosed Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (D : SliceDatum)

/-- Square integrable functions with values in the triples are sections over the slice. -/
def sliceLp : Lp SpinorPair 2 (frameVolume D.frame) ≃ₗᵢ[ℝ] Completion (SmoothSection D.pairs) :=
  D.sectionEquiv.toLinearEquiv.extendOfIsometry
    (toLpIsometry SpinorPair D.isLocalFrameOn).toLinearMap Completion.toComplₗᵢ.toLinearMap
    denseRange_toLpIsometry Completion.denseRange_coe fun v =>
      (Completion.norm_coe _).trans ((D.sectionEquiv.norm_map v).trans
        ((toLpIsometry SpinorPair D.isLocalFrameOn).norm_map v).symm)

theorem sliceLp_toLp (v : FrameFields D.isLocalFrameOn SpinorPair) :
    D.sliceLp v.toLp = (D.sectionEquiv v : Completion (SmoothSection D.pairs)) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ v

/-- **Multiplication with a continuous field** of linear maps. -/
def fieldTerm : C(D.Slice, SpinorPair →L[ℝ] SpinorPair) →L[ℝ] D.ZeroTerm :=
  haveI := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  haveI := SeibergWitten.secondCountableTopology_of_compact D.isLocalFrameOn
  (D.sliceLp.toContinuousLinearEquiv.arrowCongr D.sliceLp.toContinuousLinearEquiv :
    _ →L[ℝ] D.ZeroTerm) ∘L fieldOp (frameVolume D.frame)

variable {D}

theorem fieldTerm_sliceLp {A : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    {f g : Lp SpinorPair 2 (frameVolume D.frame)}
    (h : g =ᵐ[frameVolume D.frame] fun y => A y (f y)) :
    D.fieldTerm A (D.sliceLp f) = D.sliceLp g := by
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D.isLocalFrameOn
  have h1 : fieldOp (frameVolume D.frame) A f = g := Lp.ext ((coeFn_fieldOp _ A f).trans h.symm)
  exact congrArg D.sliceLp ((congrArg (fieldOp (frameVolume D.frame) A)
    (D.sliceLp.symm_apply_apply f)).trans h1)

theorem fieldTerm_coe {A : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
    {v w : FrameFields D.isLocalFrameOn SpinorPair} (h : ∀ y, w y = A y (v y)) :
    D.fieldTerm A (D.sectionEquiv v) =
      (D.sectionEquiv w : Completion (SmoothSection D.pairs)) := by
  rw [← sliceLp_toLp, ← sliceLp_toLp]
  refine fieldTerm_sliceLp ?_
  filter_upwards [coeFn_toLp v, coeFn_toLp w] with y h1 h2
  rw [h1, h2, h]

theorem fieldTerm_mul (A B : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)) :
    D.fieldTerm (A * B) = D.fieldTerm A ∘L D.fieldTerm B := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := D.sliceLp.surjective x
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := SeibergWitten.secondCountableTopology_of_compact D.isLocalFrameOn
  have h1 := coeFn_fieldOp (frameVolume D.frame) B f
  have h2 := coeFn_fieldOp (frameVolume D.frame) A (fieldOp (frameVolume D.frame) B f)
  rw [ContinuousLinearMap.comp_apply, fieldTerm_sliceLp h1, fieldTerm_sliceLp h2]
  refine fieldTerm_sliceLp (h2.trans ?_)
  filter_upwards [h1] with y h1
  rw [h1]
  rfl

theorem fieldTerm_one : D.fieldTerm 1 = .id ℝ _ := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := D.sliceLp.surjective x
  exact fieldTerm_sliceLp (.of_forall fun _ => rfl)

end FurtherProofs.MonopoleKnot.SliceDatum
