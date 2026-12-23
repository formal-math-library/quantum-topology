/-
The two notions of a product of Lie superalgebras agree.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.Basic
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Simple
import Canon.Published2.LieSuper.Product

/-!
# Products of Lie superalgebras in the two parts of the library

## Main results

* `Published2.Links.SuperLie.toOfficial_pi`: the product `Canon.FiniteType.LieSuperalgebra.pi` of a
  family of Lie superalgebras is the official product `Published2.LieSuper.product`.
-/

namespace Published2.Links.SuperLie

variable {K ι : Type*} [Field K] {L : ι → Type*} [∀ k, AddCommGroup (L k)] [∀ k, Module K (L k)]

/-- **Products of Lie superalgebras agree**: for every family of Lie superalgebras over a field, the
product of the proofs is the official product, with the same even part, odd part and bracket. -/
theorem toOfficial_pi (g : ∀ k, Canon.FiniteType.LieSuperalgebra K (L k)) :
    toOfficial (Canon.FiniteType.LieSuperalgebra.pi g) =
      Published2.LieSuper.product fun k => toOfficial (g k) :=
  rfl

end Published2.Links.SuperLie
