/-
Lifting along the forgetful module 2-functor respects identities and composites.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.LiftForget

/-!
# Identities and composites of lifts

* `HigherFusion.Reduction.liftForgetId`: the lift of an identity is an identity.
* `HigherFusion.Reduction.liftForgetComp`: the lift of a composite is the composite of the lifts.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

section Core

variable {B : Type*} [Bicategory B]

/-- The comparison of an identity moved along unitors. -/
theorem core_lift_id {p q : B} (χ : p ⟶ q) {I₀ : p ⟶ p} (ε : I₀ ≅ 𝟙 p) :
    (whiskerRightIso (λ_ χ).symm (𝟙 q) ≪≫ (ρ_ (𝟙 p ≫ χ) ≪≫ (λ_ (𝟙 p ≫ χ)).symm ≪≫
        whiskerRightIso ε.symm (𝟙 p ≫ χ)) ≪≫ whiskerLeftIso I₀ (λ_ χ)).hom =
      (ρ_ χ ≪≫ (λ_ χ).symm ≪≫ whiskerRightIso ε.symm χ).hom := by
  simp

/-- Comparisons moved along unitors paste to the comparison moved along unitors. -/
theorem core_lift_comp {p q q₁ q₂ p₁ p₂ : B} {x : p ⟶ q} {y : p₁ ⟶ q₁} {z : p₂ ⟶ q₂}
    {v : q ⟶ q₁} {v' : q₁ ⟶ q₂} {u : p ⟶ p₁} {u' : p₁ ⟶ p₂} {w : p ⟶ p₂}
    (n : (𝟙 p ≫ x) ≫ v ≅ u ≫ 𝟙 p₁ ≫ y) (n' : (𝟙 p₁ ≫ y) ≫ v' ≅ u' ≫ 𝟙 p₂ ≫ z)
    (mg : u ≫ u' ≅ w) :
    ((α_ x v v').symm ≪≫
        whiskerRightIso (whiskerRightIso (λ_ x).symm v ≪≫ n ≪≫ whiskerLeftIso u (λ_ y)) v' ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso u (whiskerRightIso (λ_ y).symm v' ≪≫ n' ≪≫ whiskerLeftIso u' (λ_ z)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso mg z).hom =
      (whiskerRightIso (λ_ x).symm (v ≫ v') ≪≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso n v' ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso u n' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso mg (𝟙 p₂ ≫ z)) ≪≫
          whiskerLeftIso w (λ_ z)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ n.hom ▷ v' ⊗≫ u ◁ n'.hom ⊗≫
        ((u ≫ u') ◁ (λ_ z).hom ≫ mg.hom ▷ z) := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Core

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {e : M} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {A : ModuleTwoCategory MC N} {F G H : ModuleTwoFunctor A (algModule MC μ η)}

/-- The lift of an identity is an identity. -/
def liftForgetId
    (h : ∀ m : N, (endMonad MC.toTensorAssociator μ η).Mem (F.obj m) (F.obj m)
      ((𝟙 (F.comp (forgetModule MC μ η)) : F.comp (forgetModule MC μ η) ⟶ _).trans.app m)) :
    liftForget (𝟙 (F.comp (forgetModule MC μ η))) h ≅ 𝟙 F :=
  isoMk (Pseudofunctor.StrongTrans.isoMk (fun m => TransMonad.isoMk (Iso.refl _))
      fun {m m'} x => by
        change (F.map x).1 ◁ 𝟙 (𝟙 (F.obj m').obj) ≫ ((ρ_ (F.map x).1).hom ≫ (λ_ (F.map x).1).inv) =
          ((ρ_ (F.map x).1).hom ≫ (λ_ (F.map x).1).inv) ≫ 𝟙 (𝟙 (F.obj m).obj) ▷ (F.map x).1
        simp)
    fun c m => by
      have h' := core_lift_id (F.χApp c m).1
        ((ModuleTwoCategory.regular MC).actIdIso c (F.obj m).obj)
      change (F.χApp c m).1 ◁ 𝟙 (𝟙 _) ≫ (idComparison F c m).hom =
        (liftComparisonVal (𝟙 (F.comp (forgetModule MC μ η))) c m).hom ≫
          MC.tensor.map₂ (f := 𝟙 c ×ₘ 𝟙 (F.obj m).obj) (g := 𝟙 c ×ₘ 𝟙 (F.obj m).obj)
            (𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 (F.obj m).obj)) ▷ (F.χApp c m).1
      exact (congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans ((Category.id_comp _).trans
        (h'.symm.trans ((congrArg (_ ≫ ·) ((congrArg (· ▷ _) (MC.tensor.map₂_id _)).trans
          (id_whiskerRight _ _))).trans (Category.comp_id _)).symm))

variable {θ : F.comp (forgetModule MC μ η) ⟶ G.comp (forgetModule MC μ η)}
  {φ : G.comp (forgetModule MC μ η) ⟶ H.comp (forgetModule MC μ η)}
  (hθ : ∀ m : N, (endMonad MC.toTensorAssociator μ η).Mem (F.obj m) (G.obj m) (θ.trans.app m))
  (hφ : ∀ m : N, (endMonad MC.toTensorAssociator μ η).Mem (G.obj m) (H.obj m) (φ.trans.app m))
  (h : ∀ m : N, (endMonad MC.toTensorAssociator μ η).Mem (F.obj m) (H.obj m)
    ((θ ≫ φ).trans.app m))

/-- The composite of two lifts is the lift of the composite. -/
def liftForgetComp : liftForget θ hθ ≫ liftForget φ hφ ≅ liftForget (θ ≫ φ) h :=
  isoMk (Pseudofunctor.StrongTrans.isoMk (fun m => TransMonad.isoMk (Iso.refl _))
      fun {m m'} x => by
        exact (congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans ((Category.id_comp _).trans
          ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _)).symm))
    fun c m => by
      have h' := core_lift_comp (θ.comparison c m) (φ.comparison c m)
        ((ModuleTwoCategory.regular MC).mergeRight c (θ.trans.app m) (φ.trans.app m))
      change (F.χApp c m).1 ◁ 𝟙 _ ≫ (liftComparisonVal (θ ≫ φ) c m).hom =
        (TransMonad.isoVal ((liftForget θ hθ).compComparison (liftForget φ hφ) c m)).hom ≫
          MC.tensor.map₂ (f := 𝟙 c ×ₘ (θ.trans.app m ≫ φ.trans.app m))
            (g := 𝟙 c ×ₘ (θ.trans.app m ≫ φ.trans.app m))
            (𝟙 (𝟙 c) ×ₘ 𝟙 (θ.trans.app m ≫ φ.trans.app m)) ▷ (H.χApp c m).1
      exact (congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans ((Category.id_comp _).trans
        (h'.symm.trans ((congrArg (_ ≫ ·) ((congrArg (· ▷ _) (MC.tensor.map₂_id _)).trans
          (id_whiskerRight _ _))).trans (Category.comp_id _)).symm))

end HigherFusion.Reduction
