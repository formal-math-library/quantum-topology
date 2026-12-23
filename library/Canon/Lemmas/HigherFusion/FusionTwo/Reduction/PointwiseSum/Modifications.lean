/-
Module modifications out of a pointwise sum.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Fill
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.Desc

/-!
# Module modifications out of a pointwise sum

Module modifications out of a sum are the families of module modifications between the composites
with the inclusions.

* `HigherFusion.ModuleTwoFunctor.PointwiseSum.modification_hom_ext`: uniqueness.
* `HigherFusion.ModuleTwoFunctor.PointwiseSum.lift`: existence.
* `HigherFusion.ModuleTwoFunctor.PointwiseSum.liftIso`: invertible module modifications.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor.PointwiseSum

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {J : Type*}
  {F : J → ModuleTwoFunctor A B} (S : PointwiseSum F) {H : ModuleTwoFunctor A B}
  {θ₁ θ₂ : S.sumModule ⟶ H}

/-- Whiskering with the inclusions is faithful on module modifications. -/
theorem modification_hom_ext {X Y : θ₁ ⟶ θ₂} (h : ∀ j, S.inclusion j ◁ X = S.inclusion j ◁ Y) :
    X = Y :=
  Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m => (S.cover m).hom_ext fun j =>
    congrArg (fun Γ => Γ.1.as.app m) (h j))

variable (Z : ∀ j, S.inclusion j ≫ θ₁ ⟶ S.inclusion j ≫ θ₂)

/-- The component of a lifted module modification. -/
def liftApp (m : M) : θ₁.trans.app m ⟶ θ₂.trans.app m :=
  ((S.cover m).exists_whiskerLeft fun j => (Z j).1.as.app m).choose

/-- The components restrict to the given ones. -/
theorem whiskerLeft_liftApp (m : M) (j : J) : S.left m j ◁ S.liftApp Z m = (Z j).1.as.app m :=
  ((S.cover m).exists_whiskerLeft fun j => (Z j).1.as.app m).choose_spec j

/-- **A family of module modifications on the summands gives one out of the sum.** -/
def lift : θ₁ ⟶ θ₂ :=
  ⟨⟨⟨S.liftApp Z, fun {m m'} x => (S.cover m).hom_ext fun j => by
    have hZ : SquareComm (((S.inclusion j).trans ≫ θ₁.trans).naturality x)
        (((S.inclusion j).trans ≫ θ₂.trans).naturality x) (S.left m j ◁ S.liftApp Z m)
        (S.left m' j ◁ S.liftApp Z m') :=
      (congrArg₂ (SquareComm _ _) (S.whiskerLeft_liftApp Z m j)
        (S.whiskerLeft_liftApp Z m' j)).mpr ((Z j).1.as.naturality x)
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat] at hZ
    exact hZ.whiskerLeft_of_pasteNat _⟩⟩,
  fun c m => (S.actCover c m).hom_ext fun j => by
    have hZ : SquareComm ((S.inclusion j).compComparison θ₁ c m)
        ((S.inclusion j).compComparison θ₂ c m)
        (B.act.map₂ (f := 𝟙 c ×ₘ (S.left m j ≫ θ₁.trans.app m))
          (g := 𝟙 c ×ₘ (S.left m j ≫ θ₂.trans.app m)) (𝟙 (𝟙 c) ×ₘ (S.left m j ◁ S.liftApp Z m)))
        (S.left (A.actObj c m) j ◁ S.liftApp Z (A.actObj c m)) :=
      (congrArg₂ (SquareComm _ _)
        (congrArg (fun e => B.act.map₂ (f := 𝟙 c ×ₘ (S.left m j ≫ θ₁.trans.app m))
          (g := 𝟙 c ×ₘ (S.left m j ≫ θ₂.trans.app m)) (𝟙 (𝟙 c) ×ₘ e))
          (S.whiskerLeft_liftApp Z m j))
        (S.whiskerLeft_liftApp Z (A.actObj c m) j)).mpr ((Z j).2 c m)
    have h := (squareComm_compComparison (S.inclusion j) θ₁ c m).comp (hZ.comp
      (SquareComm.inv (B.mergeRight c _ _) (Iso.refl _)
        (squareComm_compComparison (S.inclusion j) θ₂ c m)))
    have e : (B.mergeRight c (S.left m j) (θ₁.trans.app m)).hom ≫
        B.act.map₂ (f := 𝟙 c ×ₘ (S.left m j ≫ θ₁.trans.app m))
          (g := 𝟙 c ×ₘ (S.left m j ≫ θ₂.trans.app m)) (𝟙 (𝟙 c) ×ₘ (S.left m j ◁ S.liftApp Z m)) ≫
        (B.mergeRight c (S.left m j) (θ₂.trans.app m)).inv =
        B.actHom (𝟙 c) (S.left m j) ◁ B.act.map₂ (f := 𝟙 c ×ₘ θ₁.trans.app m)
          (g := 𝟙 c ×ₘ θ₂.trans.app m) (𝟙 (𝟙 c) ×ₘ S.liftApp Z m) := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (B.mergeRight_whiskerLeft c (S.left m j) (S.liftApp Z m))).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
        (Category.comp_id _))
    exact ((congrArg₂ (SquareComm _ _) e
      ((Category.id_comp _).trans (Category.comp_id _))).mp h).whiskerLeft_of_pasteNat _⟩

/-- A lifted module modification restricts to the given ones. -/
theorem inclusion_whiskerLeft_lift (j : J) : S.inclusion j ◁ S.lift Z = Z j :=
  Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m => S.whiskerLeft_liftApp Z m j)

/-- **Invertible module modifications on the summands give one out of the sum.** -/
def liftIso (e : ∀ j, S.inclusion j ≫ θ₁ ≅ S.inclusion j ≫ θ₂) : θ₁ ≅ θ₂ where
  hom := S.lift fun j => (e j).hom
  inv := S.lift fun j => (e j).inv
  hom_inv_id := S.modification_hom_ext fun j => by
    rw [Bicategory.whiskerLeft_comp, inclusion_whiskerLeft_lift, inclusion_whiskerLeft_lift,
      Iso.hom_inv_id, Bicategory.whiskerLeft_id]
  inv_hom_id := S.modification_hom_ext fun j => by
    rw [Bicategory.whiskerLeft_comp, inclusion_whiskerLeft_lift, inclusion_whiskerLeft_lift,
      Iso.inv_hom_id, Bicategory.whiskerLeft_id]

end HigherFusion.ModuleTwoFunctor.PointwiseSum
