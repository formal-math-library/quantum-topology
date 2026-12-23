import Canon.Lemmas.FloerAnalysis.NICE.RegularTest
import Canon.Published2.DiscAutomorphism.Strip

/-!
# Automorphisms of the disc, read on the strip

`FloerAnalysis.NICE.stripAutomorphism a c` is the product of `c` and the quotient
`(z - a) / (1 - ā z)`, read on the strip, for all complex numbers `a` and `c`.  Every use in the
proofs has `|a| < 1` and `|c| = 1`, and then it is the official automorphism of the disc on the
strip.

## Main results

* `Published2.Links.DiscAutomorphism.stripAutomorphism_eq_onStrip`
-/

open scoped Complex.UnitDisc

namespace Published2.Links.DiscAutomorphism

/-- For a point `a` of the open unit disc and `c` of the unit circle, the automorphism of the disc
on the strip is the official one, on the whole plane. -/
theorem stripAutomorphism_eq_onStrip (a : 𝔻) (c : Circle) :
    FloerAnalysis.NICE.stripAutomorphism a c = Published2.DiscAutomorphism.onStrip c a :=
  rfl

end Published2.Links.DiscAutomorphism
