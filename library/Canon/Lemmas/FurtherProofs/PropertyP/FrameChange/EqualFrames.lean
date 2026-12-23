/-
Frames which are equal on an open set are identified there.
-/
import Canon.Lemmas.Manifold.FrameIdentification

/-!
# Frames which are equal on an open set

## Main results

* `FurtherProofs.PropertyP.isFrameIdentification_ofSet`: two frames which are equal on an open set
  are identified there by the identity.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {e e' : ι → (x : M) → TangentSpace I x}

/-- Two frames which are equal on an open set are identified there. -/
theorem isFrameIdentification_ofSet {s : Set M} (hs : IsOpen s)
    (h : ∀ x ∈ s, ∀ i, e' i x = e i x) :
    IsFrameIdentification e' e (OpenPartialHomeomorph.ofSet s hs) where
  contMDiffOn := contMDiffOn_id
  contMDiffOn_symm := contMDiffOn_id
  mfderiv_eq x hx i := (DFunLike.congr_fun (mfderiv_id (I := I)) (e' i x)).trans (h x hx i)

end FurtherProofs.PropertyP
