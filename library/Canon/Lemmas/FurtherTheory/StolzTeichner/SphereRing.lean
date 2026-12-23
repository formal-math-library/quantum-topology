import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereOrthogonalRing
import Canon.FurtherNotions.CommutativeRingSpectrum

/-!
# The sphere as a commutative ring spectrum

## Main definitions

* `FurtherTheory.sphereRing`: the sphere ring spectrum.
-/

open FurtherNotions

noncomputable section

namespace FurtherTheory

/-- The sphere ring spectrum, a commutative orthogonal ring spectrum. -/
def sphereRing : CommutativeRingSpectrum where
  obj := sphereOrthogonalRing
  property := sphereOrthogonalRing_comm

end FurtherTheory
