/-
Functors between the categories of 1-morphisms of bicategories.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Folds of bicategories

The 1-morphisms of a symmetric monoidal bicategory over `⟨k⟩` are families of 1-morphisms over
`⟨1⟩`, and a map `⟨k⟩ ⟶ ⟨1⟩` multiplies some of the members. This file states which properties of
these functors are used. They preserve composites up to natural isomorphism; coherence is not
needed.

## Main definitions

* `FurtherProofs.CatC.HomFunctor B C R`: functors on the 1-morphisms between related objects.
* `FurtherProofs.CatC.IsFold e e' S P G`: the functors `P` are the members of families and `G`
  multiplies those in `S`.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂ u

namespace FurtherProofs.CatC

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

variable (B C) in
/-- Functors between the categories of 1-morphisms of related objects of two bicategories that
preserve identities and composites, naturally. -/
structure HomFunctor (R : B → C → Prop) where
  /-- The functors. -/
  functor : ∀ {a b : B} {a' b' : C}, R a a' → R b b' → (a ⟶ b) ⥤ (a' ⟶ b')
  /-- Identities go to identities. -/
  idIso : ∀ {a : B} {a' : C} (ha : R a a'), (functor ha ha).obj (𝟙 a) ≅ 𝟙 a'
  /-- Composites go to composites. -/
  compIso : ∀ {a b c : B} {a' b' c' : C} (ha : R a a') (hb : R b b') (hc : R c c') (f : a ⟶ b)
    (g : b ⟶ c), (functor ha hb).obj f ≫ (functor hb hc).obj g ≅ (functor ha hc).obj (f ≫ g)
  compIso_left : ∀ {a b c : B} {a' b' c' : C} (ha : R a a') (hb : R b b') (hc : R c c')
    {f f' : a ⟶ b} (φ : f ⟶ f') (g : b ⟶ c),
    (functor ha hb).map φ ▷ (functor hb hc).obj g ≫ (compIso ha hb hc f' g).hom =
      (compIso ha hb hc f g).hom ≫ (functor ha hc).map (φ ▷ g)
  compIso_right : ∀ {a b c : B} {a' b' c' : C} (ha : R a a') (hb : R b b') (hc : R c c')
    (f : a ⟶ b) {g g' : b ⟶ c} (ψ : g ⟶ g'),
    (functor ha hb).obj f ◁ (functor hb hc).map ψ ≫ (compIso ha hb hc f g').hom =
      (compIso ha hb hc f g).hom ≫ (functor ha hc).map (f ◁ ψ)

/-- The 1-morphisms of `B` are families of 1-morphisms of `C`, and `G` multiplies the members in
`S`: it depends on these only, and on the endomorphisms of the unit that are trivial but for one
member in `S` it is that member. -/
structure IsFold (e : B) (e' : C) {ι : Type u} (S : Set ι) {R : ι → B → C → Prop}
    (P : ∀ j, HomFunctor B C (R j)) {T : B → C → Prop} (G : HomFunctor B C T) : Prop where
  /-- The members of the unit are units. -/
  unit : ∀ j, R j e e'
  /-- The product of units is the unit. -/
  fold_unit : T e e'
  /-- The 1-morphisms are families. -/
  isEquivalence : ∀ {a b : B} {a' b' : ι → C} (ha : ∀ j, R j a (a' j)) (hb : ∀ j, R j b (b' j)),
    (Functor.pi' fun j => (P j).functor (ha j) (hb j)).IsEquivalence
  /-- The product depends on the members in `S` only. -/
  isIso_map : ∀ {a b : B} {a' b' : ι → C} (ha : ∀ j, R j a (a' j)) (hb : ∀ j, R j b (b' j))
    {a₁ b₁ : C} (ha₁ : T a a₁) (hb₁ : T b b₁) {f g : a ⟶ b} (φ : f ⟶ g),
    (∀ j ∈ S, IsIso (((P j).functor (ha j) (hb j)).map φ)) → IsIso ((G.functor ha₁ hb₁).map φ)
  /-- The product of one member with units is that member. -/
  exists_slot : ∀ j ∈ S, ∃ I : (e' ⟶ e') ⥤ (e ⟶ e),
    Nonempty (I ⋙ (P j).functor (unit j) (unit j) ≅ 𝟭 _) ∧
      (∀ i ≠ j, Nonempty (I ⋙ (P i).functor (unit i) (unit i) ≅ (Functor.const _).obj (𝟙 e'))) ∧
        Nonempty (I ⋙ G.functor fold_unit fold_unit ≅ 𝟭 _)

end FurtherProofs.CatC
