/-
Orientation data on the hyperboloid: a positive hyperbolic orbit.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicFraming

/-!
# Orientation data on the hyperboloid

## Main definition

* `FarFloer.Taubes.Hyperbolic.orientationData`: the circle, its radial frame and the framing that
  reads the real part at the origin.
-/

open Set Manifold3.RadialForm EmbeddedContact.Hyperboloid

noncomputable section

namespace FarFloer.Taubes.Hyperbolic

/-- The data: the circle from angle zero, the radial frame, the real part at the origin. -/
def orientationData : OrientationData form adaptedStructure where
  start _ := some (circle 0)
  period _ := 2 * Real.pi
  frame _ := radialField
  framing _ _ := framingBorder
  order := @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)
  isReebOrbit C hC := by
    obtain rfl : C = range circle := by rwa [reebOrbits_eq] at hC
    exact ⟨circle, isReebOrbit_circle, rfl, rfl⟩
  isFrame C hC := by
    obtain rfl : C = range circle := by rwa [reebOrbits_eq] at hC
    exact isFrame_radialField
  isFraming C hC k hk φ hφ x hx := by
    obtain rfl : C = range circle := by rwa [reebOrbits_eq] at hC
    obtain rfl : k = 1 := hk.2 isHyperbolicOrbit_circle
    obtain rfl : x = circle 0 := (Option.some_injective _ hx).symm
    exact ⟨isFraming_circle hφ, ⟨0, rfl⟩, fun j => j.elim0⟩
  isCanonical C hC h := by
    obtain rfl : C = range circle := by rwa [reebOrbits_eq] at hC
    exact absurd isHyperbolicOrbit_circle h

end FarFloer.Taubes.Hyperbolic

end
