/-
The quotient of a bicategory by the 2-morphisms through given 1-morphisms.
-/
import Canon.Lemmas.FoamCategories.Invariance.ObjectQuotient
import Canon.Lemmas.FoamCategories.Complexes.Composite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# A bicategory modulo a class of 1-morphisms

Let `Z` be a class of 1-morphisms of a locally preadditive bicategory that becomes zero in the
quotients of the hom categories after composition with any 1-morphism on either side.  Then the
quotients of the hom categories by the 2-morphisms through `Z` form a locally preadditive
bicategory, with finite biproducts of 1-morphisms if the given one has them.

## Main results

* `FoamCat.LocalQuotient`: the bicategory.
* `FoamCat.LocalQuotient.locallyPreadditive`, `FoamCat.LocalQuotient.hasFiniteBiproducts`.
-/

open CategoryTheory CategoryTheory.Bicategory Limits

universe w v u

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

/-- A class of 1-morphisms that stays killed after composition with any 1-morphism. -/
structure IsCompositionIdeal (Z : ∀ a b : B, ObjectProperty (a ⟶ b)) : Prop where
  /-- Composition on the left. -/
  left : ∀ {a b c : B} (f : a ⟶ b) {z : b ⟶ c}, Z b c z →
    𝟙 ((objectQuotientFunctor (Z a c)).obj (f ≫ z)) = 0
  /-- Composition on the right. -/
  right : ∀ {a b c : B} {z : a ⟶ b} (g : b ⟶ c), Z a b z →
    𝟙 ((objectQuotientFunctor (Z a c)).obj (z ≫ g)) = 0

variable {Z : ∀ a b : B, ObjectProperty (a ⟶ b)}

/-- The objects of the quotient of a bicategory by a class of 1-morphisms: those of the
bicategory. -/
structure LocalQuotient (hZ : IsCompositionIdeal Z) : Type u where
  /-- The object of the bicategory. -/
  as : B

variable {hZ : IsCompositionIdeal Z}

namespace LocalQuotient

instance homCategoryStruct : CategoryStruct.{v} (LocalQuotient hZ) where
  Hom a b := ObjectQuotient (Z a.as b.as)
  id a := (objectQuotientFunctor _).obj (𝟙 a.as)
  comp f g := (objectQuotientFunctor _).obj (f.as ≫ g.as)

instance homCategory (a b : LocalQuotient hZ) : Category.{w} (a ⟶ b) :=
  inferInstanceAs (Category (ObjectQuotient (Z a.as b.as)))

instance homPreadditive (a b : LocalQuotient hZ) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (ObjectQuotient (Z a.as b.as)))

/-- The functor from a hom category to its quotient. -/
abbrev functor (hZ : IsCompositionIdeal Z) (a b : LocalQuotient hZ) :
    (a.as ⟶ b.as) ⥤ ObjectQuotient (Z a.as b.as) :=
  objectQuotientFunctor (Z a.as b.as)

/-- Composition with a 1-morphism on the left, modulo `Z`. -/
def whiskerLeftFunctor {a b : LocalQuotient hZ} (f : a ⟶ b) (c : LocalQuotient hZ) :
    ObjectQuotient (Z b.as c.as) ⥤ ObjectQuotient (Z a.as c.as) :=
  haveI : ((precomposing a.as b.as c.as).obj f.as).Additive := precomposing_obj_additive _ _ _ _
  liftObjectQuotient ((precomposing a.as b.as c.as).obj f.as ⋙ functor hZ a c)
    fun _ hz => hZ.left f.as hz

/-- Composition with a 1-morphism on the right, modulo `Z`. -/
def whiskerRightFunctor (a : LocalQuotient hZ) {b c : LocalQuotient hZ} (g : b ⟶ c) :
    ObjectQuotient (Z a.as b.as) ⥤ ObjectQuotient (Z a.as c.as) :=
  haveI : ((postcomposing a.as b.as c.as).obj g.as).Additive :=
    ⟨LocallyPreadditive.add_whiskerRight _ _ _⟩
  liftObjectQuotient ((postcomposing a.as b.as c.as).obj g.as ⋙ functor hZ a c)
    fun _ hz => hZ.right g.as hz

instance whiskerLeftFunctor_additive {a b : LocalQuotient hZ} (f : a ⟶ b) (c : LocalQuotient hZ) :
    (whiskerLeftFunctor f c).Additive := by
  delta whiskerLeftFunctor
  have : ((precomposing a.as b.as c.as).obj f.as).Additive := precomposing_obj_additive _ _ _ _
  exact liftObjectQuotient_additive _ _

instance whiskerRightFunctor_additive (a : LocalQuotient hZ) {b c : LocalQuotient hZ}
    (g : b ⟶ c) : (whiskerRightFunctor a g).Additive := by
  delta whiskerRightFunctor
  have : ((postcomposing a.as b.as c.as).obj g.as).Additive :=
    ⟨LocallyPreadditive.add_whiskerRight _ _ _⟩
  exact liftObjectQuotient_additive _ _

instance bicategory : Bicategory.{w, v} (LocalQuotient hZ) where
  homCategory := homCategory
  whiskerLeft f _ _ η := (whiskerLeftFunctor f _).map η
  whiskerRight η g := (whiskerRightFunctor _ g).map η
  associator {a _ _ d} f g h := (functor hZ a d).mapIso (α_ f.as g.as h.as)
  leftUnitor {a b} f := (functor hZ a b).mapIso (λ_ f.as)
  rightUnitor {a b} f := (functor hZ a b).mapIso (ρ_ f.as)
  whiskerLeft_id f g := (whiskerLeftFunctor f _).map_id g
  whiskerLeft_comp f _ _ _ η θ := (whiskerLeftFunctor f _).map_comp η θ
  id_whiskerLeft {a b _ _} η := by
    obtain ⟨η, rfl⟩ := (functor hZ a b).map_surjective η
    exact (congrArg (functor hZ a b).map (id_whiskerLeft η)).trans (by simp; rfl)
  comp_whiskerLeft {a _ _ d} f g _ _ η := by
    obtain ⟨η, rfl⟩ := (functor hZ _ d).map_surjective η
    exact (congrArg (functor hZ a d).map (comp_whiskerLeft f.as g.as η)).trans (by simp; rfl)
  id_whiskerRight f g := (whiskerRightFunctor _ g).map_id f
  comp_whiskerRight η θ g := (whiskerRightFunctor _ g).map_comp η θ
  whiskerRight_id {a b _ _} η := by
    obtain ⟨η, rfl⟩ := (functor hZ a b).map_surjective η
    exact (congrArg (functor hZ a b).map (whiskerRight_id η)).trans (by simp; rfl)
  whiskerRight_comp {a b _ d _ _} η g h := by
    obtain ⟨η, rfl⟩ := (functor hZ a b).map_surjective η
    exact (congrArg (functor hZ a d).map (whiskerRight_comp η g.as h.as)).trans (by simp; rfl)
  whisker_assoc {a b c d} f _ _ η h := by
    obtain ⟨η, rfl⟩ := (functor hZ b c).map_surjective η
    exact (congrArg (functor hZ a d).map (whisker_assoc f.as η h.as)).trans (by simp; rfl)
  whisker_exchange {a b c _ _ _ _} η θ := by
    obtain ⟨η, rfl⟩ := (functor hZ a b).map_surjective η
    obtain ⟨θ, rfl⟩ := (functor hZ b c).map_surjective θ
    exact ((functor hZ a c).map_comp _ _).symm.trans
      ((congrArg (functor hZ a c).map (whisker_exchange η θ)).trans ((functor hZ a c).map_comp _ _))
  pentagon {a _ _ _ e} f g h i :=
    ((functor hZ a e).map_comp _ _ ▸ (functor hZ a e).map_comp _ _ ▸
      congrArg (functor hZ a e).map (pentagon f.as g.as h.as i.as) :)
  triangle {a _ c} f g :=
    ((functor hZ a c).map_comp _ _).symm.trans (congrArg (functor hZ a c).map (triangle f.as g.as))

instance locallyPreadditive : LocallyPreadditive (LocalQuotient hZ) where
  whiskerLeft_add f _ _ _ _ := (whiskerLeftFunctor f _).map_add
  add_whiskerRight _ _ g := (whiskerRightFunctor _ g).map_add

instance hasFiniteBiproducts [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] (a b : LocalQuotient hZ) :
    HasFiniteBiproducts (a ⟶ b) :=
  ⟨fun n => ⟨fun F => by
    have : PreservesBiproduct (fun j => (F j).as) (functor hZ a b) :=
      (preservesBiproductsOfShape_of_preservesProductsOfShape (functor hZ a b)).preserves
    exact HasBiproduct.mk
      ⟨_, isBilimitOfPreserves (functor hZ a b) (biproduct.isBilimit fun j => (F j).as)⟩⟩⟩

end LocalQuotient

end FoamCat

end
