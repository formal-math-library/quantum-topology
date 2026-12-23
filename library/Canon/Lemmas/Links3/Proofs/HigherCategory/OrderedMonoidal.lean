import Canon.Lemmas.Links3.Proofs.HigherCategory.JoinMonoid
import Canon.Lemmas.Links3.Proofs.HigherCategory.OrderedMonoid

/-!
# Ordered commutative monoids as symmetric monoidal quasicategories

The nerves of the powers of an ordered commutative monoid form a symmetric monoidal quasicategory
with addition as tensor product.  It is the official one of the monoid as a symmetric monoidal
category, up to isomorphism.

## Main results

* `Published3.Links.OrderedMonoidal.orderedMonoidalIso`: the two symmetric monoidal quasicategories
  correspond to each other.
-/

universe u

open CategoryTheory

namespace Published3.Links.OrderedMonoidal

attribute [local instance] OrderedSums.monoidal OrderedSums.symmetric

/-- **Ordered commutative monoids as symmetric monoidal quasicategories.**  The two structures on
the nerve of an ordered commutative monoid agree. -/
noncomputable def orderedMonoidalIso (M : Type u) [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] :
    (MonoidalQuasicategory.equiv (Canon.OrderedMonoid.orderedMonoidal M)).diagram ≅
      (MonoidalHigherCategory.ofCategory M).diagram :=
  eqToIso (JoinMonoid.diagramEquiv₀_eq _) ≪≫
    Functor.isoWhiskerRight (OrderedMonoid.orderedDiagramIso M) _

end Published3.Links.OrderedMonoidal
