import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Published3.Hyperbolic.ScrewMotion

/-!
# Screw motions in the two parts of the library

`Hyperbolic.dilationHom h` writes the screw motions along a geodesic of hyperbolic 3-space by Möbius
transformations, `Published3.Hyperbolic.screwMotion h` by a formula for the points.  The two
homomorphisms are equal.

## Main result

* `Published3.Links.ScrewMotion.dilationHom_eq_screwMotion`
-/

namespace Published3.Links.ScrewMotion

open _root_.Hyperbolic

/-- **The groups of screw motions agree**, for every isometry `h` and with the same complex
parameter. -/
theorem dilationHom_eq_screwMotion (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    dilationHom h = Published3.Hyperbolic.screwMotion h := by
  have key (u : ℂ) : moebius (affineMatrix u 0) = Published3.Hyperbolic.verticalScrewMotion u :=
    IsometryEquiv.ext fun p => UpperHalfSpace.ext
      ((affineMatrix_smul_z u 0 p).trans (add_zero _)) (affineMatrix_smul_t u 0 p)
  exact MonoidHom.ext fun u => congrArg (h * · * h⁻¹) (key u.toAdd)

end Published3.Links.ScrewMotion
