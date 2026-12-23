/-
A triangulation of the complex projective plane.
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.Kirby.ProjectivePlane

/-!
# A triangulation of the complex projective plane

## Main results

* `FurtherTheory.ProjectivePlaneTriangulation.exists_isOfClass_one`: the complex projective plane
  has a triangulation of class `C¹`.
-/

open scoped Manifold

namespace FurtherTheory.ProjectivePlaneTriangulation

/-- The complex projective plane has a triangulation of class `C¹`. -/
theorem exists_isOfClass_one : ∃ T : TriangulationB Kirby.ProjectivePlane, T.IsOfClass (𝓡 4) 1 :=
  SmoothTriangulation.exists_isOfClass_one (𝓡 4) Kirby.ProjectivePlane

end FurtherTheory.ProjectivePlaneTriangulation
