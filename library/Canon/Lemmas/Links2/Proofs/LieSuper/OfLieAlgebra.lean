/-
The two ways to regard a Lie algebra as a Lie superalgebra agree.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.Basic
import Canon.Published2.LieSuper.OfLieAlgebra

/-!
# Lie algebras as Lie superalgebras in the two parts of the library

Both parts of the library regard a Lie algebra as the Lie superalgebra with zero odd part and the same bracket.

## Main result

* `Published2.Links.SuperLie.toOfficial_ofLieAlgebra`: the two Lie superalgebras are equal.
-/

namespace Published2.Links.SuperLie

/-- **Lie algebras as Lie superalgebras agree**: for every Lie algebra over a field, the Lie
superalgebra `Canon.FiniteType.LieSuperalgebra.ofLieAlgebra` is the official
`Published2.LieSuper.ofLieAlgebra`, under the identification of the two notions of a Lie
superalgebra. -/
theorem toOfficial_ofLieAlgebra (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    toOfficial (Canon.FiniteType.LieSuperalgebra.ofLieAlgebra K L) =
      Published2.LieSuper.ofLieAlgebra K L :=
  rfl

end Published2.Links.SuperLie
