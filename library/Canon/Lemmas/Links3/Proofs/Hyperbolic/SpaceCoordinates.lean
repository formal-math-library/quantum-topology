import Canon.Lemmas.Hyperbolic.FermiHomeomorph
import Canon.Lemmas.Hyperbolic.Horospherical
import Canon.Published3.Hyperbolic.CylindricalCoordinates
import Canon.Published3.Hyperbolic.HorosphericalCoordinates

/-!
# Coordinates of hyperbolic 3-space

The horospherical coordinates and the Fermi coordinates of the proofs are the official horospherical
and cylindrical coordinates of the upper half-space, up to the order of the two horizontal ones.

## Main results

* `Published3.Links.SpaceCoordinates.horo_eq`
* `Published3.Links.SpaceCoordinates.fermiHomeomorph_eq`
-/

open Hyperbolic Real

namespace Published3.Links.SpaceCoordinates

/-- **Horospherical coordinates** are the official ones, with the last two exchanged. -/
theorem horo_eq : UpperHalfSpace.horo = horosphericalCoordinates.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)).toHomeomorph := by
  refine Homeomorph.ext fun p => ?_
  ext i
  fin_cases i <;> rfl

/-- **Fermi coordinates** about the vertical axis are the official cylindrical coordinates. -/
theorem fermiHomeomorph_eq : Tube.fermiHomeomorph = cylindricalCoordinates := by
  refine Homeomorph.ext fun p => UpperHalfSpace.ext ?_ (Tube.fermi_t p)
  refine (Tube.fermi_z p).trans ?_
  change _ = ((exp p.2 / cosh ‖p.1‖ : ℝ) : ℂ) * (((sinh ‖p.1‖ / ‖p.1‖ : ℝ) : ℂ) * p.1)
  rw [tanh_eq_sinh_div_cosh]
  push_cast
  ring

end Published3.Links.SpaceCoordinates
