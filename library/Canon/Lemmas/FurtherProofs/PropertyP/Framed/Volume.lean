/-
The group of a twist preserves the volume of the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# The volume of a twisted framed manifold

## Main results

* `FurtherProofs.PropertyP.IsTwist.measurePreserving`: the group preserves the volume.
* `FurtherProofs.PropertyP.IsTwist.ae_smul`: almost every point has good translates.
-/

open scoped Manifold ContDiff Quaternion
open Manifold MeasureTheory

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **The group preserves the volume** of the frame. -/
theorem IsTwist.measurePreserving (ht : IsTwist e q) (g : G) :
    MeasurePreserving (fun x : M => g • x) (frameVolume e) (frameVolume e) := by
  have h := (ht.isFrameIdentification g).map_restrict
  simp only [Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
    Measure.restrict_univ] at h
  exact ⟨(ht.contMDiff_smul g).continuous.measurable, h⟩

/-- What holds almost everywhere holds at all translates of almost every point. -/
theorem IsTwist.ae_smul [Countable G] (ht : IsTwist e q) {p : M → Prop}
    (h : ∀ᵐ x ∂frameVolume e, p x) : ∀ᵐ x ∂frameVolume e, ∀ g : G, p (g • x) :=
  ae_all_iff.2 fun g => (ht.measurePreserving g).quasiMeasurePreserving.ae h

end FurtherProofs.PropertyP
