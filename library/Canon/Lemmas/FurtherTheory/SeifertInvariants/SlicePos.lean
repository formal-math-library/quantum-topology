/-
A second section for the fibration of type (1, 2) of the 3-sphere.
-/
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereTubes

/-!
# A second section outside the tubes of the 3-sphere

* `Manifold3.SphereOneTwo.tubes_slicePos`: over the section with `u` positive the tubes around the
  regular and the exceptional fibre have the boundary pairs `0` and `-1`.
-/

open scoped Manifold Topology
open Set Metric

namespace Manifold3.SphereOneTwo

/-- The set `slicePos` is a section outside the tubes, with the meridians `Q` and `2 Q - H`. -/
theorem tubes_slicePos : fibration.IsSectionOff tubes slicePos ∧
    (tubes 0).HasBoundaryPair slicePos 0 ∧ (tubes 1).HasBoundaryPair slicePos (-1) :=
  ⟨SeifertFibration.isSectionOff_mirror_iff.1 mirroredTubes_isTubeSystem.2, boundaryPair_slicePos⟩

end Manifold3.SphereOneTwo
