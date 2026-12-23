import Canon.Lemmas.Links3.HigherCategory.OrderedTuples
import Canon.Lemmas.Links3.Proofs.HigherCategory.MonoidGammaObject
import Canon.Other.Proofs.Lemmas.HigherCategory.OrderedMonoid.Quasicategory

/-!
# The Γ-space of an ordered commutative monoid

The proofs have the nerves of the powers of an ordered commutative monoid, with the sums over the
fibres of based maps, on one form of Segal's category of finite pointed sets.  On the other form
they are the nerves of the official Γ-category of the monoid as a symmetric monoidal category.

## Main results

* `Published3.Links.OrderedMonoid.orderedDiagram_eq`: the diagram in terms of the powers of the
  monoid.
* `Published3.Links.OrderedMonoid.orderedDiagramIso`: the diagram and the Γ-category.
-/

universe u

open CategoryTheory HigherCat HigherCat.Bridge

namespace Published3.Links.OrderedMonoid

variable (M : Type u) [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

/-- The diagram of nerves of tuples consists of the nerves of the powers of the monoid. -/
theorem orderedDiagram_eq : toCanonGamma ⋙ Canon.OrderedMonoid.orderedDiagram M =
    OrderedSums.powers M ⋙ preordToCat ⋙ nerveFunctor := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun m k f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine nerve.ext_of_isThin (C := Canon.OrderedMonoid.Tuples M k) (funext fun i => ?_)
  let y : ComposableArrows (Canon.OrderedMonoid.Tuples M m) l.unop.len := x
  refine (MonoidGammaObject.fibreSum_eq (toCanonGamma.map f) (y.obj i)).trans ?_
  exact congrArg (fun g : m ⟶ k =>
    (Published2.GammaMonoid.gammaSet.obj (AddCommMonCat.of M)).map g (y.obj i))
    (fromCanonGamma_map_toCanonGamma f)

attribute [local instance] OrderedSums.monoidal OrderedSums.symmetric

/-- **The Γ-space of an ordered commutative monoid.**  The diagram of nerves of tuples consists of
the nerves of the official Γ-category. -/
noncomputable def orderedDiagramIso : toCanonGamma ⋙ Canon.OrderedMonoid.orderedDiagram M ≅
    pointedSet ⋙ gammaCategory M ⋙ nerveFunctor :=
  eqToIso (orderedDiagram_eq M) ≪≫
    Functor.isoWhiskerRight (OrderedSums.gammaCategoryIso rfl fun _ _ => rfl) nerveFunctor

end Published3.Links.OrderedMonoid
