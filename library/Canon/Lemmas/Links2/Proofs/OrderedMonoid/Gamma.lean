/-
The Γ-object of a preordered commutative monoid.
-/
import Canon.Lemmas.Links2.Proofs.HigherCat.MonoidChain
import Canon.Lemmas.Links2.Proofs.HigherCat.MonoidDoubleNerveSpace
import Canon.Lemmas.Links3.HigherCategory.OrderedTuples
import Canon.Published2.GammaSpace.Bar

/-!
# The Γ-object of a preordered commutative monoid

A preordered commutative monoid `M` is a symmetric monoidal category, so it has a Γ-category in the
sense of `Published3.gammaCategory`.  The proofs use a Γ-object whose values are the nerves of the
preorders of chains of composable elements of `M`.  It maps to the nerve of the official Γ-category
by the sums of the steps of the chains.  The map comes from equivalences of categories, which are
isomorphisms when `M` is partially ordered.

## Main definitions

* `Published2.Links.OrderedMonoid.toGammaCategory`: the map to the official Γ-category.
* `Published2.Links.OrderedMonoid.gammaCategoryIso`: the isomorphism for partial orders.
* `Published2.Links.OrderedMonoid.barIso`: the official bar construction and the official double
  nerve of `M`.

## Main results

* `Published2.Links.OrderedMonoid.exists_isEquivalence_toGammaCategory`: the map consists of
  equivalences.
* `Published2.Links.OrderedMonoid.map_orderedGammaIso`: the map of a monotone homomorphism.
-/

universe u

open CategoryTheory HigherCat Opposite Published3
open Published2.Links.HigherCat (chainSteps chainSteps_push pointedMap_hom monoidNerveIso)

noncomputable section

namespace Published2.Links.OrderedMonoid

/-- The nerve of a preorder, in the form of the proofs, is the nerve of every isomorphic preorder as
a category. -/
def orderNerveIso {P Q : Type u} [Preorder P] [Preorder Q] (e : P ≃o Q) : orderNerve P ≅ nerve Q :=
  NatIso.ofComponents (fun l => Equiv.toIso
    { toFun := fun c : Fin (l.unop.len + 1) →o P => (e.monotone.comp c.monotone).functor
      invFun := fun F => ⟨fun t => e.symm (F.obj t), fun _ _ h =>
        e.symm.monotone (leOfHom (F.map (homOfLE h)))⟩
      left_inv := fun _ => OrderHom.ext _ _ (funext fun _ => e.symm_apply_apply _)
      right_inv := fun _ => CategoryTheory.Functor.ext (fun _ => e.apply_symm_apply _)
        fun _ _ _ => Subsingleton.elim _ _ }) fun _ => rfl

variable (M : Type u) [CommMonoid M] [Preorder M] [IsOrderedMonoid M]

/-- The nerve of the preorder of chains of `m` elements is that of the preorder of `m`-tuples. -/
def chainNerveIso (m : ℕ) :
    orderNerve (MonoidChain M m) ≅ nerve ((OrderedSums.powers (Additive M)).obj m) :=
  orderNerveIso
    { toEquiv := chainSteps m
      map_rel_iff' := ⟨fun h => MonoidChain.le_of_steps_le h, fun h _ => h _ _⟩ }

theorem chainNerveIso_naturality {m k : ℕ} (φ : @Quiver.Hom SegalGamma _ m k) :
    orderNerve.map (MonoidChain.pushHom φ.hom.toFun) ≫ (chainNerveIso M k).hom =
      (chainNerveIso M m).hom ≫
        nerveFunctor.map (preordToCat.map ((OrderedSums.powers (Additive M)).map φ)) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine CategoryTheory.Functor.ext (C := Fin (l.unop.len + 1))
    (D := (OrderedSums.powers (Additive M)).obj k) (fun t => ?_) fun _ _ _ => Subsingleton.elim _ _
  refine (chainSteps_push φ.hom.toFun _).trans ?_
  rw [pointedMap_hom]
  rfl

/-- The Γ-object of a preordered commutative monoid of the proofs consists of the nerves of its
powers: a chain of composable elements goes to the tuple of its steps. -/
def orderedGammaIso : orderedGamma M ≅
    (OrderedSums.powers (Additive M) ⋙ preordToCat) ⋙ nerveFunctor ⋙ discreteSpace :=
  NatIso.ofComponents (fun m => discreteSpace.mapIso (chainNerveIso M m))
    fun φ => congrArg discreteSpace.map (chainNerveIso_naturality M φ)

variable {M} in
/-- The map of Γ-objects of a monotone homomorphism applies it to every entry of a tuple. -/
theorem map_orderedGammaIso {N : Type u} [CommMonoid N] [Preorder N] [IsOrderedMonoid N]
    (f : N →* M) (hf : Monotone f) (m : ℕ) :
    (orderedGamma.map f hf).app m ≫ (orderedGammaIso M).hom.app m =
      (orderedGammaIso N).hom.app m ≫ discreteSpace.map (nerveFunctor.map (preordToCat.map
        (Preord.ofHom (X := Fin m → Additive N) (Y := Fin m → Additive M)
          ⟨fun a => f.toAdditive ∘ a, fun _ _ h i => hf (h i)⟩))) :=
  rfl

attribute [local instance] OrderedSums.monoidal OrderedSums.symmetric

/-- **The Γ-object of a preordered commutative monoid** of the proofs maps to the nerve of the
official Γ-category of the monoid as a symmetric monoidal category: a chain of composable elements
goes to the sum diagram of its steps. -/
def toGammaCategory : orderedGamma M ⟶
    (pointedSet ⋙ gammaCategory (Additive M)) ⋙ nerveFunctor ⋙ discreteSpace :=
  (orderedGammaIso M).hom ≫ Functor.whiskerRight (OrderedSums.ofPowers rfl fun _ _ => rfl) _

/-- The map to the official Γ-category consists of equivalences of categories. -/
theorem exists_isEquivalence_toGammaCategory (m : ℕ) :
    ∃ F : (OrderedSums.powers (Additive M)).obj m ⥤ SumDiagram (Additive M) (pointedSet.obj m),
      F.IsEquivalence ∧ (toGammaCategory M).app m =
        (orderedGammaIso M).hom.app m ≫ discreteSpace.map (nerveMap F) :=
  ⟨_, OrderedSums.isEquivalence_ofPowers rfl (fun _ _ => rfl) m, rfl⟩

/-- For a partially ordered commutative monoid the Γ-object of the proofs is the nerve of the
official Γ-category. -/
def gammaCategoryIso (M : Type u) [CommMonoid M] [PartialOrder M] [IsOrderedMonoid M] :
    orderedGamma M ≅ (pointedSet ⋙ gammaCategory (Additive M)) ⋙ nerveFunctor ⋙ discreteSpace :=
  orderedGammaIso M ≪≫
    Functor.isoWhiskerRight (OrderedSums.gammaCategoryIso rfl fun _ _ => rfl) _

theorem gammaCategoryIso_hom (M : Type u) [CommMonoid M] [PartialOrder M] [IsOrderedMonoid M] :
    (gammaCategoryIso M).hom = toGammaCategory M :=
  rfl

/-- **The bar construction** of the Γ-object is the double nerve: the official bar construction of
the Γ-object of a preordered commutative monoid is the official double nerve of the monoid. -/
def barIso : GammaSpace.bar (orderedGamma M) ≅
    Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ monoidDoubleNerve Mᵐᵒᵖ ⋙ discrete) ⋙
      NUpleSimplicialSpace.ofSimplicial :=
  ofSimplexCompOrderedGammaIso M ≪≫ Functor.isoWhiskerRight (monoidNerveIso M) _

end Published2.Links.OrderedMonoid
