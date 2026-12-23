/-
The Riemann sphere as a bare map.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.FurtherProofs.SkeinCount.Unbordered
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The Riemann sphere as a bare map

The identity of the Riemann sphere is a bare map without boundary.

## Main result

* `SkeinCount.exists_bareMap_sphere`: there is a bare map of a closed surface with Euler
  characteristic `2`.
-/

open AlgebraicTopology Canon.Models.RiemannSphereOnePoint Set
open scoped Manifold

namespace SkeinCount

attribute [local instance] sphereChartedSpace sphere_riemannSurface

/-- The Riemann sphere is the domain of a bare map without boundary. -/
theorem exists_bareMap_sphere : ∃ u : BareMap (∅ : Set (OnePoint ℂ)), ConnectedSpace u.carrier ∧
    (𝓡∂ 2).boundary u.carrier = ∅ ∧ eulerCharacteristic u.carrier = 2 := by
  let u : BareMap (∅ : Set (OnePoint ℂ)) :=
    { carrier := Unbordered (OnePoint ℂ)
      toFun := id
      continuous_toFun := by exact continuous_id (X := OnePoint ℂ)
      mapsTo_boundary := by rw [Unbordered.boundary_eq_empty]; exact mapsTo_empty _ _
      isBare := fun p => by
        obtain ⟨q, hq⟩ := exists_ne (α := OnePoint ℂ) p
        exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ (X := OnePoint ℂ) p ▸ mem_univ q,
          hq⟩ }
  refine ⟨u, inferInstanceAs (ConnectedSpace (OnePoint ℂ)),
    Unbordered.boundary_eq_empty (S := OnePoint ℂ), ?_⟩
  exact (eulerCharacteristic_eq_of_homeomorph (X := OnePoint ℂ)
    (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp))).trans
      (by rw [eulerCharacteristic_unitSphere]; norm_num)

end SkeinCount
