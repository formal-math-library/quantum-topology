import Canon.Lemmas.LieAlgebra.Classification.EvenBridge
import Canon.Published3.Lie.PurelyEven

/-!
# The Lie algebra of a purely even Lie superalgebra, twice

A Lie superalgebra with odd part zero is a Lie algebra if `2` is invertible.  The proofs about the
classification of Lie superalgebras and the official notion put the same structure on it.

## Main results

* `Published3.Links.PurelyEven.lieRing_eq` and `Published3.Links.PurelyEven.lieAlgebra_eq`.
-/

namespace Published3.Links.PurelyEven

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Invertible (2 : R)]
  (g : LieSuperalgebraB R L) (hg : g.part 1 = ⊥)

/-- **The two Lie rings of a purely even Lie superalgebra are equal.** -/
theorem lieRing_eq :
    Published3.PurelyEven.lieRing g hg = g.lieRing hg (isUnit_of_invertible (2 : R)) :=
  rfl

/-- **The two Lie algebras of a purely even Lie superalgebra are equal.** -/
theorem lieAlgebra_eq :
    Published3.PurelyEven.lieAlgebra g hg = g.lieAlgebra hg (isUnit_of_invertible (2 : R)) :=
  rfl

end Published3.Links.PurelyEven
