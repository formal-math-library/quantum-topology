/-
The unit sphere of four-dimensional Euclidean space is an integral homology 3-sphere.
-/
import Canon.Manifold3.HomologySphere
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The 3-sphere is an integral homology sphere

* `HomologySphere.isIntegralHomologySphere_unitSphere`: the unit sphere of `ℝ⁴` is a closed
  connected 3-manifold with trivial first homology group.
-/

open scoped Manifold

namespace HomologySphere

/-- The unit sphere of `ℝ⁴` is an integral homology sphere: it is a closed 3-manifold which is
simply connected, so its first integral homology group is trivial by the Hurewicz theorem. -/
theorem isIntegralHomologySphere_unitSphere :
    Manifold3.IsIntegralHomologySphere (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  haveI : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩

end HomologySphere
