/-
Tubes of knots of `ℝ³` with a positive frame.
-/
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Positive tubes in Euclidean space

* `Knot.Tube.preservesOrientation_euclidean`: a tube of a knot of `ℝ³` with a positive frame
  preserves orientation.
-/

open scoped Manifold ContDiff

namespace Knot.Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A tube of a knot of `ℝ³` with a positive frame preserves orientation. -/
theorem preservesOrientation_euclidean (A : Tube K) (hA : 0 < A.coreFrameDet 0) :
    A.PreservesOrientation (Manifold.Orientation.euclidean 3) := by
  have h := A.preservesOrientation_toSphere_iff.2 hA
  refine (A.preservesOrientation_iff_forall_exists _).2 fun i => ⟨0, ?_⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := stereoInv) (preserves_stereoInv (A i 0))
    (h i 0) (contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((A.contMDiff_self i).mdifferentiableAt (by simp))

end Knot.Tube
