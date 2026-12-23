/-
The two notions of a simple ideal of a Lie superalgebra agree.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.DirectSum
import Canon.Published2.LieSuper.SimpleIdeal

/-!
# Simple ideals in the two parts of the library

## Main results

* `Published2.Links.SuperLie.isSimpleIdeal_toOfficial_iff`: the simple ideals of
  `Canon.FiniteType.LieSuperalgebra.IsSimpleIdeal` are those of `Published2.LieSuper.IsSimpleIdeal`.
-/

namespace Published2.Links.SuperLie

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- **Simple ideals agree**: a subspace of a Lie superalgebra over a field is a simple ideal in the
sense of the proofs exactly when it is one in the official sense. -/
theorem isSimpleIdeal_toOfficial_iff (g : Canon.FiniteType.LieSuperalgebra K L)
    (I : Submodule K L) :
    Published2.LieSuper.IsSimpleIdeal (toOfficial g) I ↔ g.IsSimpleIdeal I :=
  (isSimpleIdeal_iff g I).symm

end Published2.Links.SuperLie
