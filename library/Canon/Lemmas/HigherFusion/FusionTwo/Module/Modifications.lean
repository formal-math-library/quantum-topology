import Canon.HigherFusion.FusionTwo.ModuleCells

/-!
# Module modifications are closed under whiskering and inverses

Naturality of the composition comparison of an action, and the closure of module modifications
under left and right whiskering by module transformations and under inverses.
-/

universe w₁ v₁ u₁ w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ActionData
variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] (A : ActionData MC M)

/-- The composition comparison of an action is natural in the first pair of 1-morphisms. -/
theorem actComp_hom_naturality_left {c c' c'' : C} {m m' m'' : M} {f g : c ⟶ c'}
    (f' : c' ⟶ c'') {h l : m ⟶ m'} (h' : m' ⟶ m'') (η : f ⟶ g) (θ : h ⟶ l) :
    A.act.map₂ (f := f ×ₘ h) (g := g ×ₘ l) (η ×ₘ θ) ▷ A.actHom f' h' ≫ (A.actComp g f' l h').hom =
      (A.actComp f f' h h').hom ≫ A.act.map₂ (f := (f ≫ f') ×ₘ (h ≫ h')) (g := (g ≫ f') ×ₘ (l ≫ h'))
          ((η ▷ f') ×ₘ (θ ▷ h')) := by
  have := A.act.map₂_whisker_right (f := f ×ₘ h) (g := g ×ₘ l) (η ×ₘ θ) (f' ×ₘ h')
  simp only [actComp, Iso.symm_hom]
  change _ = _ ≫ A.act.map₂ (Bicategory.whiskerRight (f := f ×ₘ h) (g := g ×ₘ l)
      (η ×ₘ θ) (f' ×ₘ h'))
  rw [this, Iso.inv_hom_id_assoc]

/-- The composition comparison of an action is natural in the second pair of 1-morphisms. -/
theorem actComp_hom_naturality_right {c c' c'' : C} {m m' m'' : M} (f : c ⟶ c')
    {f' g' : c' ⟶ c''} (h : m ⟶ m') {h' l' : m' ⟶ m''} (η : f' ⟶ g') (θ : h' ⟶ l') :
    A.actHom f h ◁ A.act.map₂ (f := f' ×ₘ h') (g := g' ×ₘ l') (η ×ₘ θ) ≫ (A.actComp f g' h l').hom =
      (A.actComp f f' h h').hom ≫ A.act.map₂ (f := (f ≫ f') ×ₘ (h ≫ h')) (g := (f ≫ g') ×ₘ (h ≫ l'))
          ((f ◁ η) ×ₘ (h ◁ θ)) := by
  have := A.act.map₂_whisker_left (g := f' ×ₘ h') (h := g' ×ₘ l') (f ×ₘ h) (η ×ₘ θ)
  simp only [actComp, Iso.symm_hom]
  change _ = _ ≫ A.act.map₂ (Bicategory.whiskerLeft (g := f' ×ₘ h') (h := g' ×ₘ l')
      (f ×ₘ h) (η ×ₘ θ))
  rw [this, Iso.inv_hom_id_assoc]

end HigherFusion.ActionData

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G H : ModuleTwoFunctor A B}

open Transformation

/-- Whiskering a module modification on the left by a module transformation gives a module
modification. -/
theorem whiskerLeft_mem {θ : Transformation F G} {φ φ' : Transformation G H}
    {Γ : φ.trans ⟶ φ'.trans} (h : IsModuleModification Γ) (c : C) (m : M) :
    F.χApp c m ◁ (θ.trans.app (A.actObj c m) ◁ Γ.as.app (A.actObj c m)) ≫
        (θ.compComparison φ' c m).hom =
      (θ.compComparison φ c m).hom ≫
        B.act.map₂ (𝟙 (𝟙 c) ×ₘ (θ.trans.app m ◁ Γ.as.app m)) ▷ H.χApp c m := by
  simp only [compComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
  slice_lhs 1 2 => rw [associator_inv_naturality_right]
  slice_lhs 2 3 => rw [whisker_exchange]
  slice_lhs 3 4 => rw [associator_naturality_right]
  slice_lhs 4 5 => rw [← Bicategory.whiskerLeft_comp, h c m, Bicategory.whiskerLeft_comp]
  slice_lhs 5 6 => rw [associator_inv_naturality_middle]
  slice_lhs 6 7 => rw [← comp_whiskerRight, B.actComp_hom_naturality_right, comp_whiskerRight]
  simp only [Category.assoc]
  congr 6
  rw [← comp_whiskerRight, ← comp_whiskerRight]
  congr 1
  simp only [ActionData.actHomIso, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  apply Prod.ext <;> simp

/-- Whiskering a module modification on the right by a module transformation gives a module
modification. -/
theorem whiskerRight_mem {θ θ' : Transformation F G} {Γ : θ.trans ⟶ θ'.trans}
    (h : IsModuleModification Γ) (φ : Transformation G H) (c : C) (m : M) :
    F.χApp c m ◁ (Γ.as.app (A.actObj c m) ▷ φ.trans.app (A.actObj c m)) ≫
        (θ'.compComparison φ c m).hom =
      (θ.compComparison φ c m).hom ≫
        B.act.map₂ (𝟙 (𝟙 c) ×ₘ (Γ.as.app m ▷ φ.trans.app m)) ▷ H.χApp c m := by
  simp only [compComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
  slice_lhs 1 2 => rw [associator_inv_naturality_middle]
  slice_lhs 2 3 => rw [← comp_whiskerRight, h c m, comp_whiskerRight]
  slice_lhs 3 4 => rw [associator_naturality_left]
  slice_lhs 4 5 => rw [← whisker_exchange]
  slice_lhs 5 6 => rw [associator_inv_naturality_left]
  slice_lhs 6 7 => rw [← comp_whiskerRight, B.actComp_hom_naturality_left, comp_whiskerRight]
  simp only [Category.assoc]
  congr 6
  rw [← comp_whiskerRight, ← comp_whiskerRight]
  congr 1
  simp only [ActionData.actHomIso, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  apply Prod.ext <;> simp

end HigherFusion.ModuleTwoFunctor

namespace HigherFusion.ModuleTwoFunctor
variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G H K : ModuleTwoFunctor A B}
open Transformation

/-- The inverse of an invertible module modification is a module modification. -/
theorem inv_mem {θ θ' : Transformation F G} (e : θ.trans ≅ θ'.trans)
    (h : IsModuleModification e.hom) : IsModuleModification e.inv := by
  intro c m
  have h₁ : e.inv.as.app (A.actObj c m) ≫ e.hom.as.app (A.actObj c m) = 𝟙 _ :=
    congrArg (fun Γ => Γ.as.app (A.actObj c m)) e.inv_hom_id
  have h₂ : e.hom.as.app m ≫ e.inv.as.app m = 𝟙 _ :=
    congrArg (fun Γ => Γ.as.app m) e.hom_inv_id
  have h₃ : B.act.map₂ (f := 𝟙 c ×ₘ θ.trans.app m) (g := 𝟙 c ×ₘ θ'.trans.app m)
      (𝟙 (𝟙 c) ×ₘ e.hom.as.app m) ≫ B.act.map₂ (g := 𝟙 c ×ₘ θ.trans.app m)
      (𝟙 (𝟙 c) ×ₘ e.inv.as.app m) = 𝟙 _ := by
    rw [← B.act.map₂_comp]
    refine Eq.trans (congrArg B.act.map₂ ?_) (B.act.map₂_id _)
    exact Prod.ext (Category.comp_id _) h₂
  have hA := F.χApp c m ◁ e.inv.as.app (A.actObj c m) ≫= (h c m =≫
    B.act.map₂ (g := 𝟙 c ×ₘ θ.trans.app m) (𝟙 (𝟙 c) ×ₘ e.inv.as.app m) ▷ G.χApp c m)
  simp only [Category.assoc, ← comp_whiskerRight, h₃, id_whiskerRight, Category.comp_id,
    ← Bicategory.whiskerLeft_comp_assoc, h₁, Bicategory.whiskerLeft_id, Category.id_comp] at hA
  exact hA.symm

end HigherFusion.ModuleTwoFunctor
