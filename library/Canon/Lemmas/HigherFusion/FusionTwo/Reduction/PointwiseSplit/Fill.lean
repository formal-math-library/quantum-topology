/-
Module modifications out of the splitting of a pointwise split monad.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.RightTransformation

/-!
# Module modifications out of a pointwise split module 2-functor

Precomposition with the free transformation is faithful on module modifications, and a module
modification between composites with it comes from one as soon as its components do.

* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.actModification`: the action of the monad on
  the free transformation.
* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.fill`: the descended module modification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] (A : ActionData MC N)

/-- Merging is natural in the second 1-morphism. -/
theorem mergeRight_whiskerLeft (x : C) {a b c : N} (u : a ⟶ b) {v w : b ⟶ c} (t : v ⟶ w) :
    (A.mergeRight x u v).hom ≫
        A.act.map₂ (f := 𝟙 x ×ₘ (u ≫ v)) (g := 𝟙 x ×ₘ (u ≫ w)) (𝟙 (𝟙 x) ×ₘ (u ◁ t)) =
      A.actHom (𝟙 x) u ◁ A.act.map₂ (f := 𝟙 x ×ₘ v) (g := 𝟙 x ×ₘ w) (𝟙 (𝟙 x) ×ₘ t) ≫
        (A.mergeRight x u w).hom := by
  let σ : (x, a) ⟶ (x, b) := 𝟙 x ×ₘ u
  let τ : ((𝟙 x ×ₘ v) : (x, b) ⟶ (x, c)) ⟶ (𝟙 x ×ₘ w) := 𝟙 (𝟙 x) ×ₘ t
  have h : (A.act.mapComp σ (𝟙 x ×ₘ v)).inv ≫ A.act.map₂ (σ ◁ τ) =
      A.act.map σ ◁ A.act.map₂ τ ≫ (A.act.mapComp σ (𝟙 x ×ₘ w)).inv := by
    rw [A.act.map₂_whisker_left, Iso.inv_hom_id_assoc]
  simp only [mergeRight, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [← A.act.map₂_comp, ← reassoc_of% h, ← A.act.map₂_comp]
  refine congrArg (fun e => _ ≫ A.act.map₂ e) (Prod.ext ?_ ?_)
  · change (λ_ (𝟙 x)).hom ≫ 𝟙 (𝟙 x) = 𝟙 x ◁ 𝟙 (𝟙 x) ≫ (λ_ (𝟙 x)).hom
    simp
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end HigherFusion.ActionData

namespace HigherFusion.ModuleTwoFunctor

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- A composite comparison is the pasting of the factors up to merging. -/
theorem squareComm_compComparison {F G H : ModuleTwoFunctor A B} (θ : F ⟶ G) (φ : G ⟶ H) (c : C)
    (m : M) :
    SquareComm (pasteNat (θ.comparison c m) (φ.comparison c m)) (θ.compComparison φ c m)
      (B.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom
      (𝟙 (θ.trans.app (A.actObj c m) ≫ φ.trans.app (A.actObj c m))) := by
  simp [SquareComm, Transformation.compComparison_hom]

namespace PointwiseSplitting

variable {F : ModuleTwoFunctor A B} {P : F ⟶ F} {μ : P ≫ P ⟶ P} {η : 𝟙 F ⟶ P}
  (S : PointwiseSplitting P μ η) [∀ a b : N, IsIdempotentComplete (a ⟶ b)]

/-- The actions on the free 1-morphisms as a modification. -/
def actModificationTrans : P.trans ≫ S.toSplit.trans ⟶ S.toSplit.trans :=
  ⟨⟨fun m => (S.descent m).act, fun {m m'} x => by
    have h := SquareComm.of_legsComm (S.linear_sq x)
    rw [sqVPaste_symm] at h
    rw [naturality_comp_eq_pasteNat]
    exact h⟩⟩

/-- **The action of the monad on the free transformation.** -/
def actModification : P ≫ S.toSplit ⟶ S.toSplit :=
  ⟨S.actModificationTrans, fun c m => by
    have h₁ : SquareComm (P.compComparison S.toSplit c m)
        (pasteNat (P.comparison c m) (S.toSplit.comparison c m))
        (B.mergeRight c (P.trans.app m) (S.left m)).inv
        (𝟙 (P.trans.app (A.actObj c m) ≫ S.left (A.actObj c m))) :=
      SquareComm.inv (B.mergeRight c _ _) (Iso.refl _) (squareComm_compComparison P S.toSplit c m)
    have h₂ := SquareComm.of_legsComm (S.linear_χSq c m)
    rw [sqVPaste_symm] at h₂
    have e : (B.mergeRight c (P.trans.app m) (S.left m)).inv ≫
        (B.actDescent c (S.descent m)).act =
        B.act.map₂ (f := 𝟙 c ×ₘ (P.trans.app m ≫ S.left m)) (g := 𝟙 c ×ₘ S.left m)
          (𝟙 (𝟙 c) ×ₘ (S.descent m).act) := by
      rw [B.actDescent_act, Iso.inv_hom_id_assoc]
    exact (congrArg₂ (SquareComm _ _) e (Category.id_comp _)).mp (h₁.comp h₂)⟩

variable {H : ModuleTwoFunctor A B} {θ₁ θ₂ : S.splitModule ⟶ H}

/-- **A module modification with descended components descends.** -/
def fill (Z : S.toSplit ≫ θ₁ ⟶ S.toSplit ≫ θ₂) (t : ∀ m, θ₁.trans.app m ⟶ θ₂.trans.app m)
    (ht : ∀ m, S.left m ◁ t m = Z.1.as.app m) : θ₁ ⟶ θ₂ :=
  ⟨⟨⟨t, fun {m m'} x => by
    have hZ : SquareComm ((S.toSplit.trans ≫ θ₁.trans).naturality x)
        ((S.toSplit.trans ≫ θ₂.trans).naturality x) (S.left m ◁ t m) (S.left m' ◁ t m') :=
      (congrArg₂ (SquareComm _ _) (ht m) (ht m')).mpr (Z.1.as.naturality x)
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat] at hZ
    exact SquareComm.cancel_left (fun h => (S.descent m).whiskerLeft_injective h) _ hZ⟩⟩,
  fun c m => by
    have hZ : SquareComm (S.toSplit.compComparison θ₁ c m) (S.toSplit.compComparison θ₂ c m)
        (B.act.map₂ (f := 𝟙 c ×ₘ (S.left m ≫ θ₁.trans.app m))
          (g := 𝟙 c ×ₘ (S.left m ≫ θ₂.trans.app m)) (𝟙 (𝟙 c) ×ₘ (S.left m ◁ t m)))
        (S.left (A.actObj c m) ◁ t (A.actObj c m)) :=
      (congrArg₂ (SquareComm _ _)
        (congrArg (fun e => B.act.map₂ (f := 𝟙 c ×ₘ (S.left m ≫ θ₁.trans.app m))
          (g := 𝟙 c ×ₘ (S.left m ≫ θ₂.trans.app m)) (𝟙 (𝟙 c) ×ₘ e)) (ht m))
        (ht (A.actObj c m))).mpr (Z.2 c m)
    have h := (squareComm_compComparison S.toSplit θ₁ c m).comp (hZ.comp
      (SquareComm.inv (B.mergeRight c _ _) (Iso.refl _)
        (squareComm_compComparison S.toSplit θ₂ c m)))
    have e : (B.mergeRight c (S.left m) (θ₁.trans.app m)).hom ≫
        B.act.map₂ (f := 𝟙 c ×ₘ (S.left m ≫ θ₁.trans.app m))
          (g := 𝟙 c ×ₘ (S.left m ≫ θ₂.trans.app m)) (𝟙 (𝟙 c) ×ₘ (S.left m ◁ t m)) ≫
        (B.mergeRight c (S.left m) (θ₂.trans.app m)).inv =
        B.actHom (𝟙 c) (S.left m) ◁ B.act.map₂ (f := 𝟙 c ×ₘ θ₁.trans.app m)
          (g := 𝟙 c ×ₘ θ₂.trans.app m) (𝟙 (𝟙 c) ×ₘ t m) := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (B.mergeRight_whiskerLeft c (S.left m) (t m))).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
        (Category.comp_id _))
    exact SquareComm.cancel_left
      (fun h => (B.actDescent c (S.descent m)).whiskerLeft_injective h) _
      ((congrArg₂ (SquareComm _ _) e
        ((Category.id_comp _).trans (Category.comp_id _))).mp h)⟩

/-- The components of a descended module modification. -/
theorem fill_app (Z : S.toSplit ≫ θ₁ ⟶ S.toSplit ≫ θ₂)
    (t : ∀ m, θ₁.trans.app m ⟶ θ₂.trans.app m) (ht : ∀ m, S.left m ◁ t m = Z.1.as.app m)
    (m : M) : (S.fill Z t ht).1.as.app m = t m :=
  rfl

end PointwiseSplitting

end HigherFusion.ModuleTwoFunctor
