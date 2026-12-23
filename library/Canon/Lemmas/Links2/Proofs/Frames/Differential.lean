import Canon.Bridge.Proofs.Spin.Frames
import Canon.Other.Proofs.Lemmas.Manifold.SpinPullback
import Canon.Published2.OrientedFrames.Differential

/-!
# The differential on frames

`Canon.PositiveFrames.push` sends a positive frame of an oriented manifold to its image under the
differential of a map that preserves the orientation.  It is the official map of oriented frame
bundles, under the identification of the frames of the two parts of the library.

## Main results

* `Published2.Links.Frames.differential_eq_push`: the two maps of frame spaces agree.
-/

open scoped Manifold
open Manifold Module OrientedFrameBundle Published2.OrientedFrames

namespace Published2.Links.Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'}
  {n : ℕ} [NeZero n]

/-- **The maps of frame spaces agree.**  Let `f` be a continuously differentiable map that preserves
the orientation, between oriented manifolds of dimension `n > 0`.  The map of frame spaces
`Canon.PositiveFrames.push` given by `f` is the official map of oriented frame bundles given by the
differential of `f`. -/
theorem differential_eq_push (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = n) (h' : finrank ℝ E' = n) (p : OrientedFrameBundle o) :
    otherHomeomorph h' (differential hf hc (h.trans h'.symm) p) =
      Canon.PositiveFrames.push ((o.preserves_toOther_iff o' f).2 hf) hc (otherHomeomorph h p) :=
  rfl

end Published2.Links.Frames
