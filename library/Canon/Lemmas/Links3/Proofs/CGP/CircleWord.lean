import Canon.Lemmas.Links3.Proofs.Tangle.SlicedOperations
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereUnknot
import Canon.Published3.Tangle.StandardDiagrams

/-!
# The circle that draws the coloured unknot of the sphere

The proofs on coloured triples draw the unknot of the sphere by a minimum and a maximum.  Along the
correspondence `Published3.Links.slicedTangleEquiv` this is the official circle, whose left side
runs upwards.

## Main result

* `Published3.Links.slicedTangleEquiv_circleWord`
-/

namespace Published3.Links

/-- **The circles agree.** -/
theorem slicedTangleEquiv_circleWord :
    slicedTangleEquiv Canon.RibbonGraphExamples.circleWord = SlicedTangle.circle ((), true) :=
  rfl

end Published3.Links
