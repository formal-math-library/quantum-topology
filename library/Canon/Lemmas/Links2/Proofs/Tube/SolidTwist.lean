/-
The turn of the discs of the solid torus is the official twist.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelPieces
import Canon.Published2.SolidTorusTwist

/-!
# The turn of the discs of the solid torus

The proofs about Seifert manifolds turn the discs of the solid torus `c` times along the
circle.  This map is the official `c`-fold twist of the solid torus.

## Main results

* `Published2.Links.Tube.solidTwist_eq_twist`
-/

namespace Published2.Links.Tube

/-- The turn of the discs of the solid torus in the sense of the proofs is the official twist, for
all numbers of turns. -/
theorem solidTwist_eq_twist (c : ℤ) : Canon.solidTwist c = SolidTorusTwist.twist c :=
  rfl

end Published2.Links.Tube
