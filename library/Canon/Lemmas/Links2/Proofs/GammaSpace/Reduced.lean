import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Reduced
import Canon.Published2.GammaSpace.Reduced

/-!
# The quotient map to the reduced Γ-space

The proofs about invertible field theories use the map of a Γ-space to its reduced Γ-space.  This is
the official quotient map.

## Main results

* `Published2.Links.GammaSpace.toReduced_eq`: the two maps are equal.
-/

open CategoryTheory HigherCat

namespace Published2.Links.GammaSpace

/-- **Reduced Γ-spaces.** For every Γ-space the map to the reduced Γ-space that the proofs use is
the official quotient map. -/
theorem toReduced_eq (A : SegalGamma ⥤ SSet.{0}) :
    CobordismProgram.Segal.toReduced A = Published2.GammaSpace.toReduced A :=
  rfl

end Published2.Links.GammaSpace
