/-
Balanced transformations followed by a right exact linear functor.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.BalancedUnique
import Canon.Published3.TensorCat.BalancedComposition

/-!
# Balanced transformations followed by a right exact linear functor

The composition of balanced functors with right exact linear functors is a functor in the balanced
functor.  Its values on balanced transformations, and on isomorphisms of balanced functors, are
those of the proofs on balanced Deligne–Kelly products, for linear categories over a field.

## Main results

* `Published3.Links.postcompMap_eq`: balanced transformations.
* `Published3.Links.postcompMapIso_eq`: isomorphisms of balanced functors.
-/

universe w v u

namespace Published3.Links

open CategoryTheory MonoidalCategory TensorCat.BalancedFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {B B' : Canon.BalancedFunctor k C M N P}

/-- A balanced transformation followed by a right exact linear functor, in the proofs, is its image
under the composition of balanced functors with that functor. -/
theorem postcompMap_eq (η : B ⟶ B') (G : Canon.RightExactLinearFunctor k P L) :
    (otherEquivalence k C M N L).inverse.map (Canon.BalancedFunctor.postcompMap η G) =
      ((balancedComposition k C M N P L).map ((otherEquivalence k C M N P).inverse.map η)).app
        ((rightExactLinearEquivalence k P L).inverse.obj G) :=
  rfl

/-- An isomorphism of balanced functors followed by a right exact linear functor, in the proofs, is
its image under the composition of balanced functors with that functor. -/
theorem postcompMapIso_eq (η : B ≅ B') (G : Canon.RightExactLinearFunctor k P L) :
    (otherEquivalence k C M N L).inverse.mapIso (Canon.BalancedFunctor.postcompMapIso η G) =
      ((balancedComposition k C M N P L).mapIso
        ((otherEquivalence k C M N P).inverse.mapIso η)).app
        ((rightExactLinearEquivalence k P L).inverse.obj G) :=
  rfl

end Published3.Links
