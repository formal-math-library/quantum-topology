import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The Drinfeld centre of a strict monoidal category

The Drinfeld centre of the endomorphisms of an object of a strict bicategory is a strict monoidal
category.
-/

universe v' u' u'' v u

open CategoryTheory MonoidalCategory

namespace TensorCat.DrinfeldCenter

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Central objects are equal when they have the same underlying object and an isomorphism over its
identity. -/
theorem exists_eq_eqToHom {X Y : DrinfeldCenter C} (f : X ⟶ Y)
    (h : (forget C).obj X = (forget C).obj Y) (hf : (forget C).map f = eqToHom h) :
    ∃ e : X = Y, f = eqToHom e := by
  obtain ⟨x, a⟩ := X
  obtain ⟨y, b⟩ := Y
  change x = y at h
  subst h
  have hab : a = b := by
    obtain ⟨a, _, _⟩ := a
    obtain ⟨b, _, _⟩ := b
    obtain rfl : a = b := funext fun U => Iso.ext (by
      have e := halfBraiding_comm f U
      rw [show (forget C).map f = 𝟙 x from hf] at e
      exact ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id U x)).symm.trans (e.symm.trans
          ((congrArg (· ≫ _) (id_whiskerRight x U)).trans (Category.id_comp _))))))
    rfl
  subst hab
  exact ⟨rfl, hom_ext hf⟩

end

variable {B : Type u''} [Bicategory.{v', u'} B] [Bicategory.Strict B] (b : B)

/-- The Drinfeld centre of the endomorphisms of an object of a strict bicategory is strict. -/
instance : Bicategory.Strict (MonoidalSingleObj (DrinfeldCenter (b ⟶ b))) := by
  have hl (X : DrinfeldCenter (b ⟶ b)) : ∃ e, (λ_ X).hom = eqToHom e :=
    exists_eq_eqToHom _ (Category.id_comp ((forget _).obj X))
      (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso _))
  have hr (X : DrinfeldCenter (b ⟶ b)) : ∃ e, (ρ_ X).hom = eqToHom e :=
    exists_eq_eqToHom _ (Category.comp_id ((forget _).obj X))
      (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso _))
  have ha (X Y Z : DrinfeldCenter (b ⟶ b)) : ∃ e, (α_ X Y Z).hom = eqToHom e :=
    exists_eq_eqToHom _
      (Category.assoc ((forget _).obj X) ((forget _).obj Y) ((forget _).obj Z))
      (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso _ _ _))
  exact
    { id_comp := fun f => (hl f).choose
      comp_id := fun f => (hr f).choose
      assoc := fun f g h => (ha f g h).choose
      leftUnitor_eqToIso := fun f => Iso.ext (hl f).choose_spec
      rightUnitor_eqToIso := fun f => Iso.ext (hr f).choose_spec
      associator_eqToIso := fun f g h => Iso.ext (ha f g h).choose_spec }

end TensorCat.DrinfeldCenter
