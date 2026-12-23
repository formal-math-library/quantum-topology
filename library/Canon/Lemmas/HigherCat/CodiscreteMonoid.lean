import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.Links3.HigherCat.GlobularExamples

/-!
# Commutative monoids whose elements are all equivalent

The elements of a commutative monoid, with the sum as tensor product, are the objects of two
symmetric monoidal 3-categories: one with only identity morphisms and one in which any two objects
are equivalent in one way only. The first one maps to the second one by a monomorphism that is
injective on cells of every level but not on cells up to equivalence.

## Main definitions

* `HigherCat.codiscreteMonoid M`: the elements of `M`, any two of them equivalent.
* `HigherCat.toCodiscreteMonoid M`: the map to it from the elements of `M` with identities only.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (M : Type u) [AddCommMonoid M]

/-- The elements of a commutative monoid `M` under the sum, any two of them equivalent in one way
only: a symmetric monoidal 3-category with contractible levels. -/
abbrev codiscreteMonoid : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3 :=
  Published3.codiscreteGamma (gammaSet.obj (AddCommMonCat.of M) ⋙ Functor.const _)

/-- The map from the elements of a commutative monoid `M` with only identity morphisms to the
3-category in which any two of them are equivalent. -/
def toCodiscreteMonoid : (gammaConst 3).obj (AddCommMonCat.of M) ⟶ codiscreteMonoid M where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun a : Fin (show ℕ from m) → M =>
            (show ComposableArrows (Codiscrete (Fin (show ℕ from m) → M)) L.unop.len from
              (Functor.const _).obj (Codiscrete.mk a)) } }

instance : Mono (toCodiscreteMonoid M) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m => (NatTrans.mono_iff_mono_app _).2 fun K =>
    (NatTrans.mono_iff_mono_app _).2 fun L => (mono_iff_injective _).2 fun a b h => ?_
  exact congrArg Codiscrete.as (Functor.congr_obj h 0)

end HigherCat
