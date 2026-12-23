import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Published3.Hyperbolic.OrientationCharacter

/-!
# The orientation character of hyperbolic 3-space

The proofs define the sign of an isometry by the subgroup of the Möbius transformations. It is the
official orientation character, the sign of the determinant of the differential.

## Main results

* `Published3.Links.orientationSign_eq_orientationCharacter`
-/

namespace Published3.Links

open _root_.Hyperbolic

open Classical in
/-- The sign of an isometry is its orientation character. -/
theorem orientationSign_eq_orientationCharacter :
    orientationSign = Published3.Hyperbolic.orientationCharacter :=
  MonoidHom.ext fun g => if_congr
    (mem_range_moebius_iff_det_fderiv_pos g (UpperHalfSpace.mk 0 1 one_pos)) rfl rfl

end Published3.Links
