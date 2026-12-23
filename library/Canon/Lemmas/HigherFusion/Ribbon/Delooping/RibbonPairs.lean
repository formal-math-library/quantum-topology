import Canon.Lemmas.HigherFusion.Ribbon.Delooping.UnwindsPairing
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The ribbon category of objects with a root of the double braiding

In a braided category with duals take the objects with an automorphism whose square unwinds the
evaluation, and the morphisms that commute with the automorphisms.  With the balanced products of
the automorphisms this is a ribbon category, its twist the automorphism, and forgetting it is a
faithful braided functor.

## Main definitions

* `HigherFusion.RibbonPair C`: the category.
* `HigherFusion.RibbonPair.forget`: forgetting the automorphism.
* `HigherFusion.RibbonPair.twistAll`: the twist.

## Main results

* `HigherFusion.RibbonPair.isRibbon_twistAll`: it is a ribbon structure.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace HigherFusion

open Pivotal (monodromy monodromy_naturality_left monodromy_naturality_right)

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- An object with an automorphism whose square unwinds the evaluation. -/
structure RibbonPair : Type max u v where
  /-- The object. -/
  obj : C
  /-- The automorphism. -/
  twist : obj ≅ obj
  /-- Its square unwinds the evaluation. -/
  unwinds : Unwinds obj objᘁ (twist.hom ≫ twist.hom)

namespace RibbonPair

/-- The morphisms that commute with the automorphisms. -/
@[ext]
structure Hom (a b : RibbonPair C) where
  /-- The morphism. -/
  hom : a.obj ⟶ b.obj
  /-- It commutes with the automorphisms. -/
  comm : a.twist.hom ≫ hom = hom ≫ b.twist.hom

instance category : Category.{v} (RibbonPair C) where
  Hom := Hom C
  id a := ⟨𝟙 a.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.comm, Category.assoc, g.comm,
    Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Forgetting the automorphism. -/
def forget : RibbonPair C ⥤ C where
  obj a := a.obj
  map f := f.hom

variable {C}

/-- Morphisms of ribbon pairs with equal underlying morphisms are equal. -/
@[ext]
theorem hom_ext {a b : RibbonPair C} {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

instance faithful_forget : (forget C).Faithful where
  map_injective h := hom_ext h

/-- An isomorphism that commutes with the automorphisms. -/
def isoMk {a b : RibbonPair C} (e : a.obj ≅ b.obj)
    (h : a.twist.hom ≫ e.hom = e.hom ≫ b.twist.hom) : a ≅ b where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, e.hom_inv_id,
    Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The product of two pairs, with the balanced product of the automorphisms. -/
def tensor (a b : RibbonPair C) : RibbonPair C where
  obj := a.obj ⊗ b.obj
  twist := (β_ a.obj b.obj) ≪≫ (β_ b.obj a.obj) ≪≫ (a.twist ⊗ᵢ b.twist)
  unwinds := by
    have h := (a.unwinds.tensor b.unwinds).congr (X := a.obj ⊗ b.obj) (X' := (a.obj ⊗ b.obj)ᘁ)
    have e : (a.twist.hom ⊗ₘ b.twist.hom) ≫ monodromy a.obj b.obj =
        monodromy a.obj b.obj ≫ (a.twist.hom ⊗ₘ b.twist.hom) := by
      rw [tensorHom_def, Category.assoc, monodromy_naturality_right, ← Category.assoc,
        monodromy_naturality_left, Category.assoc]
    have eq : (monodromy a.obj b.obj ≫ (a.twist.hom ⊗ₘ b.twist.hom)) ≫
        monodromy a.obj b.obj ≫ (a.twist.hom ⊗ₘ b.twist.hom) =
        monodromy a.obj b.obj ≫ monodromy a.obj b.obj ≫
          ((a.twist.hom ≫ a.twist.hom) ⊗ₘ (b.twist.hom ≫ b.twist.hom)) := by
      rw [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% e]
    rw [← eq] at h
    simpa [monodromy] using h

/-- The unit pair. -/
def unit : RibbonPair C where
  obj := 𝟙_ C
  twist := Iso.refl _
  unwinds := by
    rw [Iso.refl_hom, Category.id_comp]
    exact @unwinds_unit C _ _ _ _ (RightRigidCategory.rightDual (𝟙_ C)).exact

/-- The dual pair. -/
def dual (a : RibbonPair C) : RibbonPair C where
  obj := a.objᘁ
  twist :=
    { hom := a.twist.homᘁ
      inv := a.twist.invᘁ
      hom_inv_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id] }
  unwinds := by
    have h := a.unwinds.swap (r' := (a.twist.hom ≫ a.twist.hom)ᘁ)
      (rightAdjointMate_comp_evaluation _)
    rw [comp_rightAdjointMate] at h
    exact @Unwinds.congr _ _ _ _ a.objᘁ a.objᘁᘁ a.obj _
      (BraidedCategory.exactPairing_swap a.obj a.objᘁ) _ h

instance monoidalStruct : MonoidalCategoryStruct (RibbonPair C) where
  tensorObj := tensor
  whiskerLeft a b b' f := ⟨a.obj ◁ f.hom, by
    simp only [tensor, Iso.trans_hom, tensorIso_hom, Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, f.comm]
    conv_lhs => rw [← Category.id_comp a.twist.hom, ← tensorHom_comp_tensorHom]
    simp⟩
  whiskerRight {a a'} f b := ⟨f.hom ▷ b.obj, by
    simp only [tensor, Iso.trans_hom, tensorIso_hom, Category.assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, f.comm]
    conv_lhs => rw [← Category.id_comp b.twist.hom, ← tensorHom_comp_tensorHom]
    simp⟩
  tensorHom {a b a' b'} f g := ⟨f.hom ⊗ₘ g.hom, by
    simp only [tensor, Iso.trans_hom, tensorIso_hom, Category.assoc]
    rw [tensorHom_comp_tensorHom, f.comm, g.comm, ← tensorHom_comp_tensorHom]
    simp⟩
  tensorUnit := unit
  associator a b c := isoMk (α_ a.obj b.obj c.obj) (by
    have h := Pivotal.monodromy_comp_tensorHom_assoc a.twist.hom b.twist.hom c.twist.hom
    simp only [tensor, Iso.trans_hom, tensorIso_hom, monodromy, Category.assoc] at h ⊢
    rw [← reassoc_of% h]
    simp)
  leftUnitor a := isoMk (λ_ a.obj) (by simp [tensor, unit])
  rightUnitor a := isoMk (ρ_ a.obj) (by simp [tensor, unit])

/-- Forgetting keeps all of the tensor structure. -/
def inducingData : Monoidal.InducingFunctorData (forget C) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq a b b' f := by
    change a.obj ◁ f.hom = 𝟙 _ ≫ (a.obj ◁ f.hom) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  whiskerRight_eq {a a'} f b := by
    change f.hom ▷ b.obj = 𝟙 _ ≫ (f.hom ▷ b.obj) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  tensorHom_eq f g := by
    change (f.hom ⊗ₘ g.hom) = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  associator_eq a b c := by
    change (α_ a.obj b.obj c.obj).hom = (𝟙 _ ≫ (𝟙 (a.obj ⊗ b.obj) ⊗ₘ 𝟙 c.obj)) ≫
      (α_ a.obj b.obj c.obj).hom ≫ ((𝟙 a.obj ⊗ₘ 𝟙 (b.obj ⊗ c.obj)) ≫ 𝟙 _)
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  leftUnitor_eq a := by
    change (λ_ a.obj).hom = (𝟙 _ ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 a.obj)) ≫ (λ_ a.obj).hom
    simp only [id_tensorHom_id, Category.id_comp]
  rightUnitor_eq a := by
    change (ρ_ a.obj).hom = (𝟙 _ ≫ (𝟙 a.obj ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ a.obj).hom
    simp only [id_tensorHom_id, Category.id_comp]

instance monoidal : MonoidalCategory (RibbonPair C) :=
  Monoidal.induced (forget C) inducingData

instance forgetMonoidal : (forget C).Monoidal :=
  Monoidal.fromInducedMonoidal (forget C) inducingData

instance braided : BraidedCategory (RibbonPair C) :=
  BraidedCategory.ofFaithful (forget C)
    (fun a b => isoMk (β_ a.obj b.obj) (by
      change ((β_ a.obj b.obj) ≪≫ (β_ b.obj a.obj) ≪≫ (a.twist ⊗ᵢ b.twist)).hom ≫ _ =
        _ ≫ ((β_ b.obj a.obj) ≪≫ (β_ a.obj b.obj) ≪≫ (b.twist ⊗ᵢ a.twist)).hom
      simp))
    (fun a b => by
      change 𝟙 _ ≫ (β_ a.obj b.obj).hom = _ ≫ 𝟙 _
      exact (Category.id_comp _).trans (Category.comp_id _).symm)

instance forgetBraided : (forget C).Braided where
  braided a b := by
    change 𝟙 _ ≫ (β_ a.obj b.obj).hom = _ ≫ 𝟙 _
    exact (Category.id_comp _).trans (Category.comp_id _).symm

instance hasRightDual (a : RibbonPair C) : HasRightDual a where
  rightDual := dual a
  exact :=
    { coevaluation' := ⟨η_ a.obj a.objᘁ, by
        change (𝟙 (𝟙_ C)) ≫ _ = _ ≫ ((β_ a.obj a.objᘁ) ≪≫ (β_ a.objᘁ a.obj) ≪≫
          (a.twist ⊗ᵢ a.dual.twist)).hom
        have h := a.unwinds.coevaluation
        rw [comp_whiskerRight, Category.assoc, ← coevaluation_comp_rightAdjointMate_assoc,
          monodromy_naturality_left, reassoc_of% monodromy_naturality_right] at h
        simp only [monodromy, Category.assoc] at h
        simp only [Iso.trans_hom, tensorIso_hom, dual, tensorHom_def', Category.id_comp]
        exact h.symm⟩
      evaluation' := ⟨ε_ a.obj a.objᘁ, by
        change ((β_ a.objᘁ a.obj) ≪≫ (β_ a.obj a.objᘁ) ≪≫ (a.dual.twist ⊗ᵢ a.twist)).hom ≫ _ =
          _ ≫ 𝟙 (𝟙_ C)
        have h := a.unwinds
        rw [Unwinds, whiskerLeft_comp_assoc, reassoc_of% monodromy_naturality_right,
          reassoc_of% monodromy_naturality_right] at h
        simp only [monodromy, Category.assoc] at h
        simp only [Iso.trans_hom, tensorIso_hom, dual, tensorHom_def', Category.assoc,
          Category.comp_id, rightAdjointMate_comp_evaluation]
        conv_rhs => rw [← h]⟩
      coevaluation_evaluation' := hom_ext (ExactPairing.coevaluation_evaluation a.obj a.objᘁ)
      evaluation_coevaluation' := hom_ext (ExactPairing.evaluation_coevaluation a.obj a.objᘁ) }

instance rightRigid : RightRigidCategory (RibbonPair C) where

variable (C) in
/-- The twist. -/
def twistAll : 𝟭 (RibbonPair C) ≅ 𝟭 (RibbonPair C) :=
  NatIso.ofComponents (fun a => isoMk a.twist rfl) fun f => hom_ext f.comm.symm

/-- **The pairs are a ribbon category.** -/
theorem isRibbon_twistAll : TensorCat.IsRibbon (twistAll C) :=
  ⟨fun _ _ => hom_ext rfl, fun a =>
    (eq_rightAdjointMate_of_whiskerRight_comp_evaluation (X := a) (Y := a) _ _
      (hom_ext (rightAdjointMate_comp_evaluation a.twist.hom))).symm⟩

end RibbonPair

end HigherFusion

end
