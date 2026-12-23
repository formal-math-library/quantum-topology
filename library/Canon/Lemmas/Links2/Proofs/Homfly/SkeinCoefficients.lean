import Canon.Lemmas.Homfly.ClosedSkeinMap
import Canon.Published2.HomflyCoefficients.Skein

/-!
# Change of coefficients in the framed Homfly skein

`Homfly.ClosedSkein.map h` changes the coefficients of the skein of a plane surface along a ring
homomorphism `σ`, where `h` says that the parameters go to the parameters.

## Main results

* `Published2.Links.Homfly.map_eq_skeinMap`: it is the official change of coefficients.
-/

open Homfly Published2.HomflyCoefficients

namespace Published2.Links.Homfly

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'} {x v : Rˣ} {z : R} {x' v' : R'ˣ}
  {z' : R'}

/-- **The two changes of coefficients agree**, for every homomorphism of commutative rings, every
subset of the plane and all parameters that correspond under the homomorphism. -/
theorem map_eq_skeinMap {F : Set ℂ} (h : ParamMap σ x v z x' v' z') :
    (ClosedSkein.map h : ClosedSkein F x v z →ₛₗ[σ] ClosedSkein F x' v' z') =
      skeinMap σ h.map_x h.map_v h.map_z :=
  rfl

end Published2.Links.Homfly
