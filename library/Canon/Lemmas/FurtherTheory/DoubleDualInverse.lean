/-
The double left dual inverts the double right dual, through mates of mates.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Canon.TensorCat.PivotalStructure

/-!
# The double right dual of the double left dual

In a rigid monoidal category both `(ᘁᘁX)ᘁᘁ` and `X` are right duals of right duals of `ᘁᘁX`.
The isomorphism between them is the mate of the mate of the identity of `ᘁᘁX`, and a morphism has
at most one mate of a mate (`FurtherTheory.double_ext`), so it is natural and compatible with
tensor products.

* `FurtherTheory.exists_doubleLeftDual_doubleDual`.
-/

universe v u

namespace FurtherTheory

open CategoryTheory MonoidalCategory ExactPairing TensorCat

noncomputable section

attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism has at most one mate of a mate. -/
theorem double_ext {X Y Z U V W : C} [ExactPairing X Y] [ExactPairing Y Z] [ExactPairing U V]
    [ExactPairing V W] {f f' : X ⟶ U} {g g' : V ⟶ Y} {h h' : Z ⟶ W} (hf : AreMates f g)
    (hg : AreMates g h) (hf' : AreMates f' g') (hg' : AreMates g' h') (e : f = f') : h = h' :=
  hg.ext_right hg' (hf.ext_right hf' e)

/-- If `m X Y : ᘁᘁX ⊗ ᘁᘁY ⟶ ᘁᘁ(X ⊗ Y)` are the mates of `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX`, there are natural
isomorphisms `(ᘁᘁX)ᘁᘁ ≅ X` that take the double dual of `m` to the identity. -/
theorem exists_doubleLeftDual_doubleDual [RigidCategory C]
    (m : ∀ X Y : C, (ᘁ(ᘁX : C) : C) ⊗ (ᘁ(ᘁY : C) : C) ⟶ (ᘁ(ᘁ(X ⊗ Y) : C) : C))
    (hm : ∀ X Y, AreMates (m X Y) (leftDualTensorIso X Y).hom) :
    ∃ c : ∀ X : C, (((ᘁ(ᘁX : C) : C)ᘁ : C)ᘁ : C) ≅ X,
      (∀ {X Y : C} (f : X ⟶ Y), ((ᘁ(ᘁf))ᘁ)ᘁ ≫ (c Y).hom = (c X).hom ≫ f) ∧
      ∀ X Y : C, ((m X Y)ᘁ)ᘁ ≫ (c (X ⊗ Y)).hom =
        doubleDualTensorHom (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C) ≫ ((c X).hom ⊗ₘ (c Y).hom) := by
  let a : ∀ X : C, ((ᘁ(ᘁX : C) : C)ᘁ : C) ≅ (ᘁX : C) := fun X => doubleDualIso (ᘁX : C)
  let c : ∀ X : C, (((ᘁ(ᘁX : C) : C)ᘁ : C)ᘁ : C) ≅ X := fun X =>
    @asIso _ _ _ _ ((a X).invᘁ) ⟨⟨(a X).homᘁ,
      by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id],
      by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]⟩⟩ ≪≫ doubleDualIso X
  have ha : ∀ X : C, AreMates (𝟙 (ᘁ(ᘁX : C) : C)) (a X).inv := fun X =>
    AreMates.inv (f := Iso.refl _) (areMates_doubleDualIso_hom (ᘁX : C))
  have hc : ∀ X : C, AreMates (a X).inv (c X).hom := fun X => by
    have h := (areMates_doubleDualIso_hom X).comp (areMates_rightAdjointMate (a X).inv)
    rwa [Category.id_comp] at h
  refine ⟨c, fun {X Y} f => ?_, fun X Y => ?_⟩
  · exact double_ext ((areMates_rightAdjointMate (ᘁ(ᘁf))).comp (ha Y))
      ((hc Y).comp (areMates_rightAdjointMate ((ᘁ(ᘁf))ᘁ)))
      ((ha X).comp (areMates_leftAdjointMate (ᘁf)))
      ((areMates_leftAdjointMate f).comp (hc X))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · let r := rightDualTensorIso (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C)
    have hr : AreMates (𝟙 ((ᘁ(ᘁX : C) : C) ⊗ (ᘁ(ᘁY : C) : C))) r.inv :=
      AreMates.inv (f := Iso.refl _) (areMates_rightDualIso_hom _ _)
    have hd : AreMates r.inv (doubleDualTensorHom (ᘁ(ᘁX : C) : C) (ᘁ(ᘁY : C) : C)) := by
      have h := (areMates_rightDualIso_hom
        (HasRightDual.exact (X := ((ᘁ(ᘁY : C) : C)ᘁ : C) ⊗ ((ᘁ(ᘁX : C) : C)ᘁ : C)))
        (ExactPairing.tensor (X₁ := ((ᘁ(ᘁY : C) : C)ᘁ : C)) (X₂ := ((ᘁ(ᘁX : C) : C)ᘁ : C))
          (Y₁ := (((ᘁ(ᘁY : C) : C)ᘁ : C)ᘁ : C)) (Y₂ := (((ᘁ(ᘁX : C) : C)ᘁ : C)ᘁ : C)))).comp
        (areMates_rightAdjointMate r.inv)
      rwa [Category.id_comp] at h
    refine (double_ext ((areMates_rightAdjointMate (m X Y)).comp (ha (X ⊗ Y)))
      ((hc (X ⊗ Y)).comp (areMates_rightAdjointMate ((m X Y)ᘁ)))
      (hr.comp (((ha X).whiskerRight.comp (ha Y).whiskerLeft).comp (hm X Y)))
      (((areMates_leftDualTensorIso_hom X Y).comp
        ((hc Y).whiskerRight.comp (hc X).whiskerLeft)).comp hd)
      (by simp)).trans ?_
    rw [MonoidalCategory.tensorHom_def, Category.comp_id]

end

end FurtherTheory
