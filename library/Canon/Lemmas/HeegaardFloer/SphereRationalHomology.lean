/-
A homotopy three-sphere up to homeomorphism is a rational homology sphere.
-/
import Canon.Manifold3.RationalHomologySphere
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.HurewiczCyclic

/-!
# Manifolds homeomorphic to the three-sphere

They are simply connected, so their first homology vanishes.

## Main results

* `FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere`
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace FloerAnalysis

/-- A manifold homeomorphic to the three-sphere is a rational homology sphere. -/
theorem isRationalHomologySphere_of_homeomorph_sphere {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (e : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Manifold3.IsRationalHomologySphere (𝓡 3) Y := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace Y := e.toHomotopyEquiv.simplyConnectedSpace
  have : ConnectedSpace Y := e.symm.surjective.connectedSpace e.symm.continuous
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      (X := Y) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    Finite.of_subsingleton⟩

end FloerAnalysis

end
