/-
The endomorphisms of the unit act centrally on those of an object of a module 2-category.
-/
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action
import Canon.TensorCat.DrinfeldCenter
import Canon.Lemmas.HigherFusion.FusionTwo.DualityZero
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.CentralLift
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.Intertwiner

/-!
# The endomorphisms of the unit acting on those of an object

For an object `F` of a module 2-category over a monoidal bicategory the endomorphisms `γ` of the
unit and `h` of `F` give the endomorphism `γ ▷ h` of `I ▷ F ≌ F`. The orbit `γ ↦ γ ▷ 𝟙` of the
identity is a monoidal functor, and it lifts to a braided functor to the Drinfeld centre of the
endomorphisms of `F`. For the regular module `▷` is the tensor product.

## Main results

* `HigherFusion.Reduction.orbitFunctor`: the functor `γ ↦ γ ▷ 𝟙`, read on `F`.
* `HigherFusion.Reduction.exists_braided_orbit`: it is central and braided.
-/

universe w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] (A : ModuleTwoCategory M N) (F : N)

/-- The pseudofunctor `h ↦ I ▷ h`. -/
abbrev leftActUnit : N ⥤ᵖ N :=
  (Bicategory.Prod.sectR M.tensorUnit.unit N).toPseudofunctor.comp A.act

/-- The inverse of the unit equivalence at `F`, as an equivalence `F ≌ I ▷ F`. -/
def leftUnitEquivalence : Bicategory.Equivalence F (A.actObj M.tensorUnit.unit F) :=
  .mkOfAdjointifyCounit (f := A.unit.inv.app F) (g := A.unitApp F)
    (modAppIso A.unit.counit F).symm (modAppIso A.unit.unit F).symm

/-- The action `(γ, h) ↦ γ ▷ h`, read on `F`. -/
def unitAct : EndMonoidal M.tensorUnit.unit × EndMonoidal F ⥤ EndMonoidal F :=
  pairEnd M.tensorUnit.unit F ⋙ A.act.endFunctor (M.tensorUnit.unit, F) ⋙
    (leftUnitEquivalence A F).endFunctor

instance unitActMonoidal : (unitAct A F).Monoidal := by
  unfold unitAct
  infer_instance

/-- The composition constraint of the action, followed by the image of a pair of 2-morphisms. -/
theorem unitAct_μ (p q : EndMonoidal M.tensorUnit.unit × EndMonoidal F)
    {h : (M.tensorUnit.unit, F) ⟶ (M.tensorUnit.unit, F)}
    (η : (p.1 ≫ q.1) ×ₘ (p.2 ≫ q.2) ⟶ h) :
    μ (unitAct A F) p q ≫ (unitAct A F).map (Y := (h.1, h.2)) (η.1 ×ₘ η.2) =
      ((leftUnitEquivalence A F).endFunctorCompIso (A.actHom p.1 p.2)
          (A.actHom q.1 q.2)).hom ≫
        (leftUnitEquivalence A F).hom ◁ ((A.act.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv ≫
          A.act.map₂ η) ▷ (leftUnitEquivalence A F).inv := by
  have h₁ : μ (unitAct A F) p q =
      (((leftUnitEquivalence A F).endFunctorCompIso (A.actHom p.1 p.2)
          (A.actHom q.1 q.2)).hom ≫
        (leftUnitEquivalence A F).hom ◁ (A.act.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv ▷
          (leftUnitEquivalence A F).inv) ≫
        (leftUnitEquivalence A F).hom ◁ A.act.map₂ (𝟙 ((p.1 ×ₘ p.2) ≫ (q.1 ×ₘ q.2))) ▷
          (leftUnitEquivalence A F).inv := rfl
  rw [h₁, A.act.map₂_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.assoc _ _ _)

/-- The unit acts as the identity. -/
def unitActIso (h : EndMonoidal F) :
    (unitAct A F).obj (MonoidalCategoryStruct.tensorUnit _, h) ≅ h :=
  Conjugation.compareIso ((leftActUnit A)) (leftUnitEquivalence A F)
    (fun f => A.unit.hom.naturality f) h

/-- The action of the unit is natural. -/
theorem unitActIso_naturality {h h' : EndMonoidal F} (η : h ⟶ h') :
    (unitAct A F).map (𝟙 (MonoidalCategoryStruct.tensorUnit (EndMonoidal M.tensorUnit.unit)) ×ₘ η) ≫
        (unitActIso A F h').hom = (unitActIso A F h).hom ≫ η :=
  Conjugation.compareIso_naturality ((leftActUnit A))
    (leftUnitEquivalence A F) (fun f => A.unit.hom.naturality f)
    (fun θ => A.unit.hom.naturality_naturality θ) η

/-- The action of the unit is monoidal. -/
theorem unitActIso_comp (f g : EndMonoidal F) :
    μ (unitAct A F) (MonoidalCategoryStruct.tensorUnit _, f)
          (MonoidalCategoryStruct.tensorUnit _, g) ≫
        (unitAct A F).map (Y := (𝟙 M.tensorUnit.unit, f ≫ g))
          ((λ_ (𝟙 M.tensorUnit.unit)).hom ×ₘ 𝟙 (f ≫ g)) ≫
          (unitActIso A F (f ≫ g)).hom =
      MonoidalCategoryStruct.tensorHom (unitActIso A F f).hom (unitActIso A F g).hom := by
  refine Eq.trans ?_ ((Conjugation.compareIso_comp ((leftActUnit A))
    (leftUnitEquivalence A F) (fun f => A.unit.hom.naturality f)
    (fun f g => ?_) f g).trans (MonoidalCategory.tensorHom_def _ _).symm)
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) ?_
    exact (unitAct_μ A F (MonoidalCategoryStruct.tensorUnit _, f)
      (MonoidalCategoryStruct.tensorUnit _, g)
      ((λ_ (𝟙 M.tensorUnit.unit)).hom ×ₘ 𝟙 (f ≫ g))).trans (by
        rw [show (λ_ (𝟙 M.tensorUnit.unit)).hom = (ρ_ (𝟙 M.tensorUnit.unit)).hom from
          unitors_equal]
        rfl)
  · refine Eq.trans ?_ (A.unit.hom.naturality_comp f g)
    symm
    exact (congrArg ((A.unit.hom.naturality (f ≫ g)).hom ≫ ·)
      (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)

/-- The pseudofunctor `c ↦ c ▷ F`. -/
abbrev rightTensorObj : B ⥤ᵖ N :=
  (Bicategory.Prod.sectL B F).toPseudofunctor.comp A.act

/-- `γ ↦ γ ▷ 𝟙`. -/
def tensorRightEnd : EndMonoidal M.tensorUnit.unit ⥤
    EndMonoidal (A.actObj M.tensorUnit.unit F) :=
  (rightTensorObj A F).endFunctor M.tensorUnit.unit

instance tensorRightEndMonoidal : (tensorRightEnd A F).Monoidal :=
  inferInstanceAs ((rightTensorObj A F).endFunctor M.tensorUnit.unit).Monoidal

/-- The orbit `γ ↦ γ ▷ 𝟙` of the identity, read on `F`. -/
def orbitFunctor : EndMonoidal M.tensorUnit.unit ⥤ EndMonoidal F :=
  tensorRightEnd A F ⋙ (leftUnitEquivalence A F).endFunctor

instance orbitFunctorMonoidal : (orbitFunctor A F).Monoidal := by
  unfold orbitFunctor
  infer_instance

/-- The equivalence `F ≌ I ▷ (I ▷ F)`. -/
def leftUnitEquivalence₂ : Bicategory.Equivalence F
    (A.actObj M.tensorUnit.unit (A.actObj M.tensorUnit.unit F)) :=
  .mkOfAdjointifyCounit
    (f := A.unit.inv.app F ≫ A.actHom (𝟙 M.tensorUnit.unit) (A.unit.inv.app F))
    (g := A.actHom (𝟙 M.tensorUnit.unit) (A.unitApp F) ≫ A.unitApp F)
    ((modAppIso A.unit.counit F).symm ≪≫ whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso
      ((A.actIdIso _ _).symm ≪≫
        A.actHomIso (λ_ _).symm (modAppIso A.unit.counit F).symm ≪≫
        (A.actComp _ _ _ _).symm) _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (modAppIso A.unit.unit F).symm _ ≪≫ λ_ _) ≪≫ A.actComp _ _ _ _ ≪≫
      A.actHomIso (λ_ _) (modAppIso A.unit.unit F).symm ≪≫ A.actIdIso _ _)

/-- The middle triangle, with the unit inverted. -/
def actUnitInvMiddle (c : B) :
    A.actHom (𝟙 c) (A.unit.inv.app F) ≅
      A.actHom (M.rInv c) (𝟙 F) ≫ A.assocApp c M.tensorUnit.unit F :=
  (λ_ _).symm ≪≫
    whiskerRightIso ((A.actIdIso c F).symm ≪≫
      A.actHomIso (M.rInvHomId c).symm (λ_ (𝟙 F)).symm ≪≫
      (A.actComp (M.rInv c) (M.tensorUnit.rApp c) (𝟙 F) (𝟙 F)).symm)
      (A.actHom (𝟙 c) (A.unit.inv.app F)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (A.actHom (M.rInv c) (𝟙 F))
      (whiskerRightIso (A.mu c F) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (A.assocApp c M.tensorUnit.unit F)
          (A.actComp _ _ _ _ ≪≫ A.actHomIso (λ_ _) (modAppIso A.unit.unit F).symm ≪≫
            A.actIdIso c _) ≪≫ ρ_ _)

end HigherFusion.Reduction

namespace HigherFusion.Reduction.Intertwiner

variable {P : Type*} [Category P] [MonoidalCategory P] {B : Type u} [Bicategory.{w, v} B]
  {a b : B} {Y : P ⥤ EndMonoidal b} [Y.LaxMonoidal]

/-- A family conjugated by an equivalence is intertwined with the family. -/
def conjugated (e : Bicategory.Equivalence a b) (Y : P ⥤ EndMonoidal b) [Y.LaxMonoidal] :
    Intertwiner (Y ⋙ e.endFunctor) Y e.hom where
  sq p := (conjugation e).sq (Y.obj p)
  natural f := (conjugation e).natural (Y.map f)
  comp p q := by
    have h := ((conjugation e).comp (Y.obj p) (Y.obj q)).comp ((conjugation e).natural (μ Y p q))
    have hY : μ (𝟭 (EndMonoidal b)) (Y.obj p) (Y.obj q) ≫ (𝟭 _).map (μ Y p q) = μ Y p q :=
      Category.id_comp _
    rw [hY] at h
    exact h

variable {X X' : P ⥤ EndMonoidal a} {_ : X.LaxMonoidal} {_ : X'.LaxMonoidal}

/-- Isomorphic families are intertwined along the identity. -/
def ofIso (i : ∀ p, X.obj p ≅ X'.obj p)
    (hi : ∀ {p q : P} (f : p ⟶ q), X.map f ≫ (i q).hom = (i p).hom ≫ X'.map f)
    (him : ∀ p q, μ X p q ≫ (i (MonoidalCategoryStruct.tensorObj p q)).hom =
      ((i p).hom ▷ X.obj q ≫ X'.obj p ◁ (i q).hom) ≫ μ X' p q) :
    Intertwiner X X' (𝟙 a) where
  sq p := ρ_ (X.obj p) ≪≫ i p ≪≫ (λ_ (X'.obj p)).symm
  natural {p q} f := by
    unfold LegsComm
    simp
    exact hi f
  comp p q := by
    unfold LegsComm
    simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ (μ X p q ≫ (i (MonoidalCategoryStruct.tensorObj p q)).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((i p).hom ▷ X.obj q ≫ X'.obj p ◁ (i q).hom) ⊗≫ μ X' p q ⊗≫ 𝟙 _ := by
          rw [him]; bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory

/-- Families with the same values and constraints are intertwined along the identity. -/
def ofEq (h₀ : X.obj = X'.obj)
    (h₁ : ∀ {p q : P} (f : p ⟶ q), HEq (X.map f) (X'.map f))
    (h₂ : ∀ p q, HEq (μ X p q) (μ X' p q)) :
    Intertwiner X X' (𝟙 a) :=
  ofIso (fun p => eqToIso (congrFun h₀ p))
    (fun {p q} f => by
      have := h₁ f
      revert this
      generalize X.map f = x
      simp only [eqToIso.hom]
      generalize congrFun h₀ p = e
      generalize congrFun h₀ q = e'
      revert e e' x
      rw [h₀]
      intro x e e' hx
      simp
      exact eq_of_heq hx)
    (fun p q => by
      have := h₂ p q
      revert this
      generalize μ X p q = x
      simp only [eqToIso.hom]
      generalize congrFun h₀ p = e
      generalize congrFun h₀ q = e'
      generalize congrFun h₀ (MonoidalCategoryStruct.tensorObj p q) = e''
      revert e e' e'' x
      rw [h₀]
      intro x e e' e'' hx
      simp
      exact eq_of_heq hx)

end HigherFusion.Reduction.Intertwiner

namespace HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] (A : ModuleTwoCategory M N) (F : N)

/-- `(γ, δ) ↦ γ ▷ (δ ▷ 𝟙)`. -/
abbrev doubleAct : EndMonoidal M.tensorUnit.unit × EndMonoidal M.tensorUnit.unit ⥤
    EndMonoidal (A.actObj M.tensorUnit.unit (A.actObj M.tensorUnit.unit F)) :=
  (Functor.prod (𝟭 _) (tensorRightEnd A F) ⋙
    pairEnd M.tensorUnit.unit (A.actObj M.tensorUnit.unit F)) ⋙
    A.act.endFunctor (M.tensorUnit.unit, A.actObj M.tensorUnit.unit F)

/-- The action on an orbit, intertwined with the double action. -/
def actOrbitIntertwiner :
    Intertwiner (((Functor.prod (𝟭 _) (orbitFunctor A F) ⋙
        pairEnd M.tensorUnit.unit F) ⋙
        A.act.endFunctor (M.tensorUnit.unit, F)) ⋙ (leftUnitEquivalence A F).endFunctor)
      (doubleAct A F) (leftUnitEquivalence₂ A F).hom :=
  (Intertwiner.conjugated (leftUnitEquivalence A F) _).trans
    (((Intertwiner.id (𝟭 (EndMonoidal M.tensorUnit.unit))).prod
      (Intertwiner.conjugated (leftUnitEquivalence A F)
        (tensorRightEnd A F))).mapPseudofunctor A.act)

/-- Three endomorphisms of the unit and of `F` as one of the triple. -/
def tripleAct : EndMonoidal M.tensorUnit.unit × EndMonoidal M.tensorUnit.unit ⥤
    EndMonoidal (((M.tensorUnit.unit, M.tensorUnit.unit), F) : (B × B) × N) :=
  UnitBraiding.pairFunctor M.tensorUnit.unit M.tensorUnit.unit ⋙
    (Bicategory.Prod.sectL (B × B) F).toPseudofunctor.endFunctor
      (M.tensorUnit.unit, M.tensorUnit.unit)

instance tripleActMonoidal : (tripleAct (M := M) F).Monoidal :=
  inferInstanceAs (UnitBraiding.pairFunctor M.tensorUnit.unit M.tensorUnit.unit ⋙
    (Bicategory.Prod.sectL (B × B) F).toPseudofunctor.endFunctor
      (M.tensorUnit.unit, M.tensorUnit.unit)).Monoidal

/-- The orbit of a product, intertwined with the double action. -/
def orbitMulIntertwiner :
    Intertwiner (((UnitBraiding.pairFunctor M.tensorUnit.unit M.tensorUnit.unit ⋙
        M.tensor.endFunctor (M.tensorUnit.unit, M.tensorUnit.unit)) ⋙
        (UnitBraiding.unitEquivalence M.tensorUnit).endFunctor) ⋙
        tensorRightEnd A F ⋙ (leftUnitEquivalence A F).endFunctor)
      (doubleAct A F) (leftUnitEquivalence₂ A F).hom := by
  let mulX := UnitBraiding.pairFunctor M.tensorUnit.unit M.tensorUnit.unit ⋙
    M.tensor.endFunctor (M.tensorUnit.unit, M.tensorUnit.unit)
  let R := tensorRightEnd A F
  let k₀ : Intertwiner ((mulX ⋙ (UnitBraiding.unitEquivalence M.tensorUnit).endFunctor) ⋙
      R ⋙ (leftUnitEquivalence A F).endFunctor)
      (((mulX ⋙ (UnitBraiding.unitEquivalence M.tensorUnit).endFunctor) ⋙ R) ⋙
        (leftUnitEquivalence A F).endFunctor) (𝟙 F) :=
    Intertwiner.ofEq rfl (fun _ => HEq.rfl) fun p q => heq_of_eq (by simp)
  let k₁ := Intertwiner.conjugated (leftUnitEquivalence A F)
    ((mulX ⋙ (UnitBraiding.unitEquivalence M.tensorUnit).endFunctor) ⋙ R)
  let k₂ := (Intertwiner.conjugated (UnitBraiding.unitEquivalence M.tensorUnit)
    mulX).mapPseudofunctor (rightTensorObj A F)
  let k₃ : Intertwiner
      (mulX ⋙ (rightTensorObj A F).endFunctor
        (M.tensorObj M.tensorUnit.unit M.tensorUnit.unit))
      (tripleAct (M := M) F ⋙ ((M.tensor.prod (Pseudofunctor.id N)).comp A.act).endFunctor
        ((M.tensorUnit.unit, M.tensorUnit.unit), F)) (𝟙 _) :=
    Intertwiner.ofEq rfl (fun _ => HEq.rfl) fun p q => heq_of_eq (by
      change ((rightTensorObj A F).mapComp (M.tensorHom p.1 p.2) (M.tensorHom q.1 q.2)).inv ≫
          (rightTensorObj A F).map₂ ((M.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv ≫
            M.tensor.map₂ (𝟙 ((p.1 ×ₘ p.2) ≫ (q.1 ×ₘ q.2)))) =
        (((M.tensor.prod (Pseudofunctor.id N)).comp A.act).mapComp ((p.1 ×ₘ p.2) ×ₘ 𝟙 F)
            ((q.1 ×ₘ q.2) ×ₘ 𝟙 F)).inv ≫
          ((M.tensor.prod (Pseudofunctor.id N)).comp A.act).map₂
            (((Bicategory.Prod.sectL (B × B) F).toPseudofunctor.mapComp (p.1 ×ₘ p.2)
                (q.1 ×ₘ q.2)).inv ≫
              (Bicategory.Prod.sectL (B × B) F).toPseudofunctor.map₂
                (𝟙 ((p.1 ×ₘ p.2) ≫ (q.1 ×ₘ q.2))))
      simp
      change ((A.act.mapComp _ _).inv ≫ _) ≫ _ = ((A.act.mapComp _ _).inv ≫ _) ≫ _
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (CategoryStruct.comp _) ?_
      change A.act.map₂ _ ≫ A.act.map₂ _ ≫ A.act.map₂ _ =
        A.act.map₂ _ ≫ A.act.map₂ _
      simp only [← PrelaxFunctor.map₂_comp]
      refine (congrArg A.act.map₂ ?_).trans (A.act.map₂_comp _ _)
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ ((M.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv ≫
            M.tensor.map₂ (𝟙 ((p.1 ×ₘ p.2) ≫ (q.1 ×ₘ q.2)))) =
          (M.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv ≫
            M.tensor.map₂ (𝟙 ((p.1 ×ₘ p.2) ≫ (q.1 ×ₘ q.2)) ≫
              𝟙 ((p.1 ×ₘ p.2) ≫ (q.1 ×ₘ q.2)))
        simp
      · change (λ_ (𝟙 F)).hom ≫ 𝟙 (𝟙 F) = 𝟙 _ ≫ ((ρ_ (𝟙 F)).hom ≫ 𝟙 (𝟙 F))
        simp [unitors_equal])
  let k₄ := (Intertwiner.ofTransformation A.assoc.hom
    ((M.tensorUnit.unit, M.tensorUnit.unit), F)).precompose (tripleAct (M := M) F)
  let k₅ : Intertwiner
      (tripleAct (M := M) F ⋙ ((Bicategory.Prod.reassoc B B N).toPseudofunctor.comp
        (((Pseudofunctor.id B).prod A.act).comp A.act)).endFunctor
        ((M.tensorUnit.unit, M.tensorUnit.unit), F))
      (doubleAct A F) (𝟙 _) :=
    Intertwiner.ofEq rfl (fun _ => HEq.rfl) fun p q => heq_of_eq (by
      change (((A.act.mapComp (p.1 ×ₘ A.actHom p.2 (𝟙 F))
              (q.1 ×ₘ A.actHom q.2 (𝟙 F))).inv ≫ A.act.map₂ _) ≫ A.act.map₂ _) ≫
          A.act.map₂ _ =
        (A.act.mapComp (p.1 ×ₘ A.actHom p.2 (𝟙 F))
          (q.1 ×ₘ A.actHom q.2 (𝟙 F))).inv ≫ A.act.map₂ _
      refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
        (congrArg (CategoryStruct.comp _) ?_)
      refine (congrArg (CategoryStruct.comp _) (A.act.map₂_comp _ _).symm).trans
        ((A.act.map₂_comp _ _).symm.trans (congrArg A.act.map₂ ?_))
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 (p.1 ≫ q.1) ≫ 𝟙 (p.1 ≫ q.1) = 𝟙 _ ≫ 𝟙 (p.1 ≫ q.1)
        simp
      · change (A.act.mapComp (p.2 ×ₘ 𝟙 F) (q.2 ×ₘ 𝟙 F)).inv ≫
            A.act.map₂ (𝟙 _) ≫ A.act.map₂
              (((𝟙 (p.2 ≫ q.2) ≫ 𝟙 (p.2 ≫ q.2)) ×ₘ ((λ_ (𝟙 F)).hom ≫ 𝟙 (𝟙 F)))) =
          𝟙 _ ≫ (A.act.mapComp (p.2 ×ₘ 𝟙 F) (q.2 ×ₘ 𝟙 F)).inv ≫
            A.act.map₂ (𝟙 (p.2 ≫ q.2) ×ₘ (λ_ (𝟙 F)).hom)
        simp only [← PrelaxFunctor.map₂_comp, Category.id_comp, Category.comp_id])
  exact (k₀.trans (k₁.trans (k₂.trans (k₃.trans (k₄.trans k₅))))).reindex
    (λ_ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _) ≪≫
      (actUnitInvMiddle A F M.tensorUnit.unit).symm))

/-- The action on an orbit is the orbit of the product. -/
def actOrbitIso (p : EndMonoidal M.tensorUnit.unit × EndMonoidal M.tensorUnit.unit) :
    (unitAct A F).obj (p.1, (orbitFunctor A F).obj p.2) ≅
      (orbitFunctor A F).obj ((UnitBraiding.mulFunctor M.tensorUnit).obj p) :=
  Intertwiner.compare (leftUnitEquivalence₂ A F) (actOrbitIntertwiner A F)
    (orbitMulIntertwiner A F) p

/-- The comparison is natural. -/
theorem actOrbitIso_naturality
    {p q : EndMonoidal M.tensorUnit.unit × EndMonoidal M.tensorUnit.unit} (f : p ⟶ q) :
    (unitAct A F).map (Prod.mkHom f.1 ((orbitFunctor A F).map f.2)) ≫ (actOrbitIso A F q).hom =
      (actOrbitIso A F p).hom ≫
        (orbitFunctor A F).map ((UnitBraiding.mulFunctor M.tensorUnit).map f) :=
  Intertwiner.compare_natural (leftUnitEquivalence₂ A F) (actOrbitIntertwiner A F)
    (orbitMulIntertwiner A F) f

/-- The comparison is monoidal. -/
theorem actOrbitIso_comp
    (p q : EndMonoidal M.tensorUnit.unit × EndMonoidal M.tensorUnit.unit) :
    μ (unitAct A F) (p.1, (orbitFunctor A F).obj p.2) (q.1, (orbitFunctor A F).obj q.2) ≫
        (unitAct A F).map (Prod.mkHom (𝟙 (MonoidalCategoryStruct.tensorObj p.1 q.1))
          (μ (orbitFunctor A F) p.2 q.2)) ≫
          (actOrbitIso A F (MonoidalCategoryStruct.tensorObj p q)).hom =
      MonoidalCategoryStruct.tensorHom (actOrbitIso A F p).hom (actOrbitIso A F q).hom ≫
        μ (orbitFunctor A F) ((UnitBraiding.mulFunctor M.tensorUnit).obj p)
            ((UnitBraiding.mulFunctor M.tensorUnit).obj q) ≫
          (orbitFunctor A F).map (μ (UnitBraiding.mulFunctor M.tensorUnit) p q) := by
  have h := Intertwiner.compare_comp (leftUnitEquivalence₂ A F) (actOrbitIntertwiner A F)
    (orbitMulIntertwiner A F) p q
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc]
  refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·) ?_))
  · refine congrArg (· ≫ _) ?_
    simp only [unitAct, Functor.LaxMonoidal.comp_μ, Functor.map_comp, Category.assoc]
    rfl
  · simp [orbitFunctor, UnitBraiding.mulFunctor]

/-- **The orbit of the identity is a braided functor to the Drinfeld centre.** Its values are
centralized by the objects whose half-braidings invert the images of the commutations. -/
theorem exists_braided_orbit
    (θ : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit) :
    letI := UnitBraiding.endSwapBraided M.tensorUnit θ
    ∃ (Φ : EndMonoidal M.tensorUnit.unit ⥤ TensorCat.DrinfeldCenter (EndMonoidal F))
      (_ : Φ.Braided),
      Φ ⋙ TensorCat.DrinfeldCenter.forget (EndMonoidal F) = orbitFunctor A F ∧
      ∀ (γ : EndMonoidal M.tensorUnit.unit) (L : TensorCat.DrinfeldCenter (EndMonoidal F)),
        ((unitAct A F).obj (γ, MonoidalCategoryStruct.tensorUnit (EndMonoidal F)) ◁
            (unitActIso A F L.1).inv ≫
          (BraidedDualizability.ThreeCells.mappedCommutation (unitAct A F)
              (crossCommutation γ L.1)).hom ≫
            (unitActIso A F L.1).hom ▷ _ ≫
              (L.2.β ((unitAct A F).obj (γ,
                MonoidalCategoryStruct.tensorUnit (EndMonoidal F)))).hom = 𝟙 _) →
        (β_ (Φ.obj γ) L).hom ≫ (β_ L (Φ.obj γ)).hom = 𝟙 _ :=
  letI := UnitBraiding.endSwapBraided M.tensorUnit θ
  exists_braided_lift (unitAct A F) (orbitFunctor A F) (unitActIso A F)
    (unitActIso_naturality A F) (unitActIso_comp A F) (UnitBraiding.mulFunctor M.tensorUnit)
    (UnitBraiding.mulLeftIso M.tensorUnit) (UnitBraiding.mulRightIso M.tensorUnit θ)
    (UnitBraiding.mulLeftIso_naturality M.tensorUnit) (UnitBraiding.mulLeftIso_comp M.tensorUnit)
    (actOrbitIso A F) (actOrbitIso_naturality A F) (actOrbitIso_comp A F)
    (UnitBraiding.mulUnit_endSwap M.tensorUnit θ)

section Linear

variable {k : Type*} [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N] [A.IsLinear k]

include k in
/-- The orbit functor is additive. -/
theorem orbitFunctor_additive : (orbitFunctor A F).Additive where
  map_add {γ γ' η η'} := by
    change (leftUnitEquivalence A F).hom ◁ A.actHom₂ (η + η') (𝟙 (𝟙 F)) ▷
        (leftUnitEquivalence A F).inv =
      (leftUnitEquivalence A F).hom ◁ A.actHom₂ η (𝟙 (𝟙 F)) ▷
          (leftUnitEquivalence A F).inv +
        (leftUnitEquivalence A F).hom ◁ A.actHom₂ η' (𝟙 (𝟙 F)) ▷
          (leftUnitEquivalence A F).inv
    have h := ModuleTwoCategory.IsLinear.map₂_add_smul_left (k := k) (A := A) η η' (𝟙 (𝟙 F)) 1
    simp only [one_smul] at h
    rw [h, LocallyLinear.add_whiskerRight k, LocallyLinear.whiskerLeft_add k]

/-- The orbit functor is linear. -/
theorem orbitFunctor_linear : (orbitFunctor A F).Linear k where
  map_smul {γ γ'} η c := by
    change (leftUnitEquivalence A F).hom ◁ A.actHom₂ (c • η) (𝟙 (𝟙 F)) ▷
        (leftUnitEquivalence A F).inv =
      c • ((leftUnitEquivalence A F).hom ◁ A.actHom₂ η (𝟙 (𝟙 F)) ▷
        (leftUnitEquivalence A F).inv)
    have h0 := ModuleTwoCategory.IsLinear.map₂_add_smul_left (k := k) (A := A) (0 : γ ⟶ γ') 0
      (𝟙 (𝟙 F)) 1
    rw [smul_zero, add_zero, one_smul, left_eq_add] at h0
    have h := ModuleTwoCategory.IsLinear.map₂_add_smul_left (k := k) (A := A) (0 : γ ⟶ γ') η
      (𝟙 (𝟙 F)) c
    rw [zero_add, h0, zero_add] at h
    rw [h, LocallyLinear.smul_whiskerRight c, LocallyLinear.whiskerLeft_smul _ c]

end Linear

end HigherFusion.Reduction

end
