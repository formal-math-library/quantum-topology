/-
An isotopy of a knot moves its unit conormal through Legendrian tori.
-/
import Canon.Lemmas.Knot.ConormalR3.AmbientIsotopy
import Canon.Lemmas.FurtherProofs.ConormalTorus.CompactIsotopy

/-!
# The unit conormal along an isotopy of the knot

A smooth isotopy of a knot in space moves its carrier by ambient diffeomorphisms, so the unit
conormal moves by a Legendrian isotopy.

## Main results

* `KnotContact.legendrianIsotopic_unitConormal_of_isotopicB`
-/

namespace KnotContact

/-- Isotopic knots have unit conormals that are Legendrian isotopic. -/
theorem legendrianIsotopic_unitConormal_of_isotopicB {K K' : SpaceKnot} (h : K.IsotopicB K') :
    LegendrianIsotopic (unitConormal K) (unitConormal K') :=
  legendrianIsotopic_unitConormal
    (FurtherProofs.ConormalTorus.ambientIsotopic_carrier_of_isotopicB h)

end KnotContact
