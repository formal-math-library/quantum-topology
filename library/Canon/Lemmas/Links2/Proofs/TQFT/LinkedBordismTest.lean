import Canon.Lemmas.Links2.Proofs.TQFT.LinkedBordismMap
import Canon.Lemmas.Links2.Proofs.TQFT.UniversalSpace

/-!
# The test of a linked bordism

For an invariant `θ` of closed linked bordisms the proofs attach a space to every surface, by the
universal construction.  A linked bordism from the surface to the empty surface gives a linear form
on it, which is that of the universal construction.

## Main result

* `Published2.Links.LinkedBordismTest.evaluate_spaceEquiv`
-/

namespace Published2.Links.LinkedBordismTest

open Canon LinkedBordismMap

/-- **The linear form of a linked bordism** is the official one of the test for the universal
construction with the values `θ (y ∘ x)`. -/
theorem evaluate_spaceEquiv (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ)
    {S : ExtendedSurface} (y : LinkedBordism S ExtendedSurface.empty) (v : bhmvSpace θ S) :
    UniversalConstruction.evaluate (fun x y => closedPairing θ S y x) y
      (UniversalSpace.spaceEquiv (closedPairing θ S) v) = bhmvSpace.evaluate θ y v :=
  UniversalSpace.evaluate_spaceEquiv (closedPairing θ S) y v

end Published2.Links.LinkedBordismTest
