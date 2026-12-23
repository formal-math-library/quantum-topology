import Canon.Lemmas.FurtherTheory.FusionTwo.EvaluationCube
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.Evaluation

/-!
# Evaluation of endofunctors of the regular module preserves tensor products
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion HigherFusion.ModuleTwoFunctor ModuleTwoCategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherTheory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {F F' F'' G G' G'' : ModuleTwoFunctor (regular MC) (regular MC)}

/-- The square of `F(1) ⊗ G(1) ⟶ G(F(1))` at two module transformations. -/
def evalPairNat (θ : F ⟶ F') (φ : G ⟶ G') :
    MC.tensorHom (θ.trans.app MC.tensorUnit.unit) (φ.trans.app MC.tensorUnit.unit) ≫
        evalMul G' (F'.obj MC.tensorUnit.unit) ≅
      evalMul G (F.obj MC.tensorUnit.unit) ≫
        G.map (θ.trans.app MC.tensorUnit.unit) ≫ φ.trans.app (F'.obj MC.tensorUnit.unit) :=
  whiskerRightIso (prodSplit MC.tensor (θ.trans.app MC.tensorUnit.unit)
      (φ.trans.app MC.tensorUnit.unit)).symm _ ≪≫
    sqVPaste (evalMulNat G (θ.trans.app MC.tensorUnit.unit))
      (evalMulMap φ (F'.obj MC.tensorUnit.unit))

/-- The square is the pasting of two, up to the splitting of its leg. -/
theorem evalPairNat_split (θ : F ⟶ F') (φ : G ⟶ G') :
    LegsComm (evalPairNat θ φ) (sqVPaste (evalMulNat G (θ.trans.app MC.tensorUnit.unit))
        (evalMulMap φ (F'.obj MC.tensorUnit.unit)))
      (prodSplit MC.tensor (θ.trans.app MC.tensorUnit.unit)
        (φ.trans.app MC.tensorUnit.unit)).inv (𝟙 _) := by
  simp [LegsComm, evalPairNat]

theorem evalPairNat_legsComm {θ θ' : F ⟶ F'} {φ φ' : G ⟶ G'} (Γ : θ ⟶ θ') (Δ : φ ⟶ φ') :
    LegsComm (evalPairNat θ φ) (evalPairNat θ' φ')
      (MC.tensor.map₂ (f := θ.trans.app MC.tensorUnit.unit ×ₘ φ.trans.app MC.tensorUnit.unit)
        (g := θ'.trans.app MC.tensorUnit.unit ×ₘ φ'.trans.app MC.tensorUnit.unit)
        (Γ.1.as.app MC.tensorUnit.unit ×ₘ Δ.1.as.app MC.tensorUnit.unit))
      (G.map₂ (Γ.1.as.app MC.tensorUnit.unit) ▷ φ.trans.app (F'.obj MC.tensorUnit.unit) ≫
        G.map (θ'.trans.app MC.tensorUnit.unit) ◁ Δ.1.as.app (F'.obj MC.tensorUnit.unit)) := by
  have h := ((evalPairNat_split θ φ).comp
    ((evalMulNat_legsComm (Γ.1.as.app MC.tensorUnit.unit)).sqVPaste
      (evalMulMap_legsComm Δ (F'.obj MC.tensorUnit.unit)))).comp
    (LegsComm.inv (prodSplit MC.tensor _ _).symm (Iso.refl _) (evalPairNat_split θ' φ'))
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mp h
  · rw [Category.assoc]
    exact (Iso.inv_comp_eq _).2 (prodSplit_naturality MC.tensor _ _)
  · simp

/-- The inverse of a horizontal composite of two invertible 2-morphisms. -/
theorem core_hcomp_inv_hom {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c} {r : a ⟶ c} (e : f ≅ f')
    (e' : g ≅ g') (z : f' ≫ g' ⟶ r) :
    (e.inv ▷ g' ≫ f ◁ e'.inv) ≫ e.hom ▷ g ≫ f' ◁ e'.hom ≫ z = z := by
  rw [Category.assoc, whisker_exchange_assoc]
  simp

/-- Identities on both sides of a 2-morphism. -/
theorem core_hcomp_id {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {r : a ⟶ c} (z : f ≫ g ⟶ r) :
    ((𝟙 f ▷ g ≫ f ◁ 𝟙 g) ≫ z) ≫ (Iso.refl r).inv = z := by
  simp

/-- The squares compose. -/
theorem evalPairNat_comp (θ : F ⟶ F') (φ : G ⟶ G') (θ' : F' ⟶ F'') (φ' : G' ⟶ G'') :
    LegsComm (sqVPaste (evalPairNat θ φ) (evalPairNat θ' φ')) (evalPairNat (θ ≫ θ') (φ ≫ φ'))
      (MC.tensor.mapComp
        (θ.trans.app MC.tensorUnit.unit ×ₘ φ.trans.app MC.tensorUnit.unit)
        (θ'.trans.app MC.tensorUnit.unit ×ₘ φ'.trans.app MC.tensorUnit.unit)).inv
      (interleave (φ.trans.naturality (θ'.trans.app MC.tensorUnit.unit)).inv
        (G.mapComp (θ.trans.app MC.tensorUnit.unit) (θ'.trans.app MC.tensorUnit.unit)).inv
        (𝟙 _)) := by
  have h := (((evalPairNat_split θ φ).sqVPaste (evalPairNat_split θ' φ')).comp
    (legsComm_interleave (evalMulMap_exchange φ (θ'.trans.app MC.tensorUnit.unit))
      (evalMulNat_comp (θ.trans.app MC.tensorUnit.unit) (θ'.trans.app MC.tensorUnit.unit))
      (evalMulMap_comp φ φ' (F''.obj MC.tensorUnit.unit)))).comp
    (LegsComm.inv (prodSplit MC.tensor _ _).symm (Iso.refl _)
      (evalPairNat_split (θ ≫ θ') (φ ≫ φ')))
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mp h
  · rw [Category.assoc]
    refine (congrArg (fun t => _ ≫ t) (prodSplit_comp MC.tensor _ _ _ _)).trans ?_
    exact core_hcomp_inv_hom _ _ _
  · exact core_hcomp_id _

/-- An exchange that merges only one pair. -/
theorem core_interleave_id {a b c d e y : C} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {s : d ⟶ e}
    {r' : b ⟶ y} {q' : y ⟶ d} {m : a ⟶ y} (σ : q ≫ r ⟶ r' ≫ q') (μ : p ≫ r' ⟶ m) :
    ((((α_ p q (r ≫ s)).hom ≫ p ◁ (((α_ q r s).inv ≫ σ ▷ s) ≫ (α_ r' q' s).hom)) ≫
      (α_ p r' (q' ≫ s)).inv) ≫ (p ≫ r') ◁ 𝟙 (q' ≫ s)) ≫ μ ▷ (q' ≫ s) =
        interleave σ μ (𝟙 (q' ≫ s)) := by
  simp [interleave]

/-- The composition constraint of horizontal composition at the unit. -/
theorem hcompCompIso_inv_app (θ : F ⟶ F') (φ : G ⟶ G') (θ' : F' ⟶ F'') (φ' : G' ⟶ G'') (c : C) :
    (hcompCompIso θ θ' φ φ').inv.1.as.app c =
      interleave (φ.trans.naturality (θ'.trans.app c)).inv
        (G.mapComp (θ.trans.app c) (θ'.trans.app c)).inv (𝟙 _) := by
  exact core_interleave_id _ _

variable (k : Type w) [Field k] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  (MC)

/-- The source of the comparison of tensor products. -/
abbrev evalSource : LinearModuleEnd k (regular MC) × LinearModuleEnd k (regular MC) ⥤ᵖ C :=
  ((LinearModuleEnd.evaluation k (regular MC) MC.tensorUnit.unit).prod
    (LinearModuleEnd.evaluation k (regular MC) MC.tensorUnit.unit)).comp MC.tensor

/-- The target of the comparison of tensor products. -/
abbrev evalTarget : LinearModuleEnd k (regular MC) × LinearModuleEnd k (regular MC) ⥤ᵖ C :=
  (LinearModuleEnd.tensor k (regular MC)).comp
    (LinearModuleEnd.evaluation k (regular MC) MC.tensorUnit.unit)

theorem evalPairNat_mapComp {p q r : LinearModuleEnd k (regular MC) × LinearModuleEnd k (regular MC)}
    (f : p ⟶ q) (g : q ⟶ r) :
    LegsComm (sqVPaste (evalPairNat f.1.hom f.2.hom) (evalPairNat g.1.hom g.2.hom))
      (evalPairNat (f.1.hom ≫ g.1.hom) (f.2.hom ≫ g.2.hom)) ((evalSource MC k).mapComp f g).inv
      ((evalTarget MC k).mapComp f g).inv := by
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mp
    (evalPairNat_comp f.1.hom f.2.hom g.1.hom g.2.hom)
  · change _ = (MC.tensor.mapComp _ _).inv ≫ MC.tensor.map₂ (𝟙 _)
    rw [PrelaxFunctor.map₂_id]
    exact (Category.comp_id _).symm
  · change _ = 𝟙 _ ≫ (hcompCompIso f.1.hom g.1.hom f.2.hom g.2.hom).inv.1.as.app
      MC.tensorUnit.unit
    rw [hcompCompIso_inv_app]
    exact (Category.id_comp _).symm

/-- The transformation `F(1) ⊗ G(1) ⟶ G(F(1))` for linear endofunctors `F`, `G` of the regular
module. -/
def evalTensor : evalSource MC k ⟶ evalTarget MC k :=
  transOfLegs (fun p => evalMul p.2.1 (p.1.1.obj MC.tensorUnit.unit))
    (fun f => evalPairNat f.1.hom f.2.hom) (fun η => evalPairNat_legsComm η.1.hom η.2.hom)
    (evalPairNat_mapComp MC k)

end FurtherTheory
