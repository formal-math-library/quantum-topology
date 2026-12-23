import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Composition
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Inverse
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Strict

/-!
# The groupoid of weak compatible monoidal equivalences

Identified multifusion 2-categories and the weak compatible monoidal equivalences between them, up
to equivalence, form a groupoid.  The strict equivalences map to it.

## Main definitions

* `HigherFusion.WeakIdentified π`: the groupoid.
* `HigherFusion.StrictIdentified.toWeakIdentified`: the functor from strict equivalences.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion

open LinearGrayCat

variable {k : Type w} [Field k]

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

/-- Identified multifusion 2-categories, with weak compatible monoidal equivalences up to
equivalence. -/
def WeakIdentified (π : E ⥤ F) [π.Braided] := IdentifiedMultifusion.{w, u} (k := k) π

namespace WeakIdentified

open IdentifiedMultifusion

instance category : Category (WeakIdentified.{w, u} (k := k) π) where
  Hom X Y := Quotient (WeakHom.setoid (X : IdentifiedMultifusion.{w, u} (k := k) π) Y)
  id X := Quotient.mk _ (WeakHom.id X)
  comp := Quotient.map₂ WeakHom.comp fun _ _ h _ _ h' => WeakHom.comp_congr h h'
  id_comp f := Quotient.inductionOn f fun H => Quotient.sound (WeakHom.id_comp H)
  comp_id f := Quotient.inductionOn f fun H => Quotient.sound (WeakHom.comp_id H)
  assoc f g h := Quotient.inductionOn₃ f g h fun G H K => Quotient.sound (WeakHom.comp_assoc G H K)

variable {X Y Z : IdentifiedMultifusion.{w, u} (k := k) π}

/-- The class of a weak compatible monoidal equivalence. -/
def mk (H : WeakHom X Y) : (show WeakIdentified.{w, u} (k := k) π from X) ⟶
    (show WeakIdentified.{w, u} (k := k) π from Y) :=
  Quotient.mk _ H

theorem mk_eq_iff {H K : WeakHom X Y} : mk H = mk K ↔ H ≈ K := Quotient.eq

theorem mk_comp (G : WeakHom X Y) (H : WeakHom Y Z) : mk (G.comp H) = mk G ≫ mk H := rfl

theorem exists_mk_eq {X Y : WeakIdentified.{w, u} (k := k) π} (f : X ⟶ Y) :
    ∃ H : WeakHom (X : IdentifiedMultifusion.{w, u} (k := k) π) Y, mk H = f :=
  Quotient.exists_rep f

theorem exists_comp_eq_id {X Y : WeakIdentified.{w, u} (k := k) π} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  obtain ⟨H, rfl⟩ := exists_mk_eq f
  obtain ⟨K, h⟩ := WeakHom.exists_comp_equiv_id H
  exact ⟨mk K, Quotient.sound h⟩

instance isIso_hom {X Y : WeakIdentified.{w, u} (k := k) π} (f : X ⟶ Y) : IsIso f := by
  obtain ⟨g, h⟩ := exists_comp_eq_id f
  obtain ⟨f', h'⟩ := exists_comp_eq_id g
  have : f = f' := by
    rw [← Category.comp_id f, ← h', ← Category.assoc, h, Category.id_comp]
  exact ⟨g, h, this ▸ h'⟩

instance (H : WeakHom X Y) : IsIso (mk H) :=
  isIso_hom (mk H)

end WeakIdentified

namespace StrictIdentified

/-- Strict compatible equivalences as weak ones. -/
def toWeakIdentified :
    StrictIdentified.{w, u} (k := k) π ⥤ WeakIdentified.{w, u} (k := k) π where
  obj X := X
  map f := WeakIdentified.mk (toWeakHom f)
  map_id _ := WeakIdentified.mk_eq_iff.2 toWeakHom_id
  map_comp f g := WeakIdentified.mk_eq_iff.2 (toWeakHom_comp f g)

end StrictIdentified

end HigherFusion
