/-
The exchange of a half-braided endofunctor with endofunctors commutes with the actions.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.BackCross
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.BraidingActionSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MonoidalitySquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TurnedSquare

/-!
# Exchanges commute with the actions

Let `M` be a module 2-category over `C` and let `X` be a half-braided object among the endofunctors
of `M` over the endofunctors of `M` over `C`. It gives an endofunctor `restObj X` of `M` over `C`.
The exchange of `X` with an endofunctor `G` of `M` over `C` has squares with the actions of the
objects of `C`: these are the squares of the half-braiding with `G`. They are natural, and the
square of a tensor product is pasted from those of the factors.

* `FurtherProofs.EmergentFermions.restSquare`: the squares.
* `FurtherProofs.EmergentFermions.commutesWithAction_exchange`: their laws.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The comparison with composites is natural in both factors. -/
theorem core_mapComp_both (G : P ⥤ᵖ Q) {a b c : P} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ≅ f')
    (β : g ≅ g') : (G.map₂Iso α).hom ▷ G.map g ≫ G.map f' ◁ (G.map₂Iso β).hom ≫
        (G.mapComp f' g').symm.hom =
      (G.mapComp f g).symm.hom ≫ (G.map₂Iso (whiskerRightIso α g ≪≫ whiskerLeftIso f' β)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, G.map₂_whisker_right,
    G.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc]

/-- Changing the second factor twice. -/
theorem core_trans_whiskerLeft {a b c : Q} {h : a ⟶ c} {f : a ⟶ b} {g g₁ g₂ : b ⟶ c}
    (σ : h ≅ f ≫ g) (i : g ≅ g₁) (j : g₁ ≅ g₂) :
    (σ ≪≫ whiskerLeftIso f i) ≪≫ whiskerLeftIso f j = σ ≪≫ whiskerLeftIso f (i ≪≫ j) := by
  ext
  simp

/-- Changing the first factor twice, over a pseudofunctor. -/
theorem core_trans_mapWhisker (G : P ⥤ᵖ Q) {a b : P} {c : Q} {h : G.obj a ⟶ c} {f f₁ f₂ : a ⟶ b}
    {g : G.obj b ⟶ c} (σ : h ≅ G.map f ≫ g) (i : f ≅ f₁) (j : f₂ ≅ f₁) :
    (σ ≪≫ whiskerRightIso (G.map₂Iso i) g) ≪≫ whiskerRightIso (G.map₂Iso j).symm g =
      σ ≪≫ whiskerRightIso (G.map₂Iso (i ≪≫ j.symm)) g := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc]

/-- The first side of a square can be changed in its end. -/
theorem core_squareCommSide {a b a' b' : Q} {f f₁ f₂ : a ⟶ b} {g g₁ : a' ⟶ b'} {x : a ⟶ a'}
    {y : b ⟶ b'} {N : x ≫ g ≅ f ≫ y} {S : x ≫ g₁ ≅ f₂ ≫ y} {e : f₂ ≅ f₁} {i : f ≅ f₁} {j : g ≅ g₁}
    (h : SquareComm N (S ≪≫ whiskerRightIso e y) i.hom j.hom) :
    SquareComm N S (i ≪≫ e.symm).hom j.hom := by
  unfold SquareComm at h ⊢
  rw [← cancel_mono (whiskerRightIso e y).hom]
  simpa using h

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

section Pair

variable (a b : C) (m : M)

/-- The exchange with two actions in succession is the half-braiding with the two actions. -/
def backPair :
    backApp (restObj X) a (A.actObj b m) ≫ (A.actBy a).map (backApp (restObj X) b m) ≅
      crossApp X a (A.actObj b m) ≫ (A.actBy a).map (crossApp X b m) :=
  whiskerRightIso (backCross X a (A.actObj b m)) _ ≪≫
    whiskerLeftIso _ ((A.actBy a).map₂Iso (backCross X b m))

/-- The exchange with two actions in succession is the half-braiding with their composite. -/
def pairCross :
    backApp (restObj X) a (A.actObj b m) ≫ (A.actBy a).map (backApp (restObj X) b m) ≅
      (X.braiding.app ((OppEnd.monoidal k (evalModule k A)).tensorObj ((comm k A).obj a)
        ((comm k A).obj b))).hom.trans.app m :=
  backPair X a b m ≪≫ (splitIso k (evalModule k A)
    (X.braiding.monoidality ((comm k A).obj a) ((comm k A).obj b)) m).symm

/-- It is natural in joining the two actions. -/
theorem squareComm_pairCross : SquareComm
    (actionSquare (pairPass k A a b).hom (restObj X) m)
    (natSquare k (evalModule k A) X.braiding.squares (pairPass k A a b) m)
    (pairCross X a b m).hom (backCross X (MC.tensorObj a b) m).hom :=
  core_squareCommSide (Q := M) (backCross_tensor X a b m)

end Pair

variable (G : LinearModuleEnd k A)

/-- The exchange with an endofunctor commutes with the action of an object. -/
def restSquare (c : C) (m : M) :
    X.obj.1.χApp G (A.actObj c m) ≫
        backApp ((LinearModuleEnd.monoidal k A).tensorObj G (restObj X)) c m ≅
      backApp ((LinearModuleEnd.monoidal k A).tensorObj (restObj X) G) c m ≫
        (A.actBy c).map (X.obj.1.χApp G m) :=
  turnSplit (E := M) (exchangeSplit ((comm k A).obj c).1 (restObj X) G m ≪≫
      whiskerLeftIso _ (backCross X c (G.1.obj m)))
    (actionSquare (X.braiding.app ((comm k A).obj c)).hom G m)
    (exchangeSplit ((comm k A).obj c).1 G (restObj X) m ≪≫
      whiskerRightIso (G.1.map₂Iso (backCross X c m)) _)

/-- The squares with the actions are natural in the object of the module. -/
theorem restSquare_object (c : C) {m m' : M} (x : m ⟶ m') : SquareComm
    (pasteNat ((exchange X.obj.1 G).naturality ((A.actBy c).map x))
      (exchangeNat ((comm k A).obj c).1 ((LinearModuleEnd.monoidal k A).tensorObj G (restObj X)) x))
    (pasteNat
      (exchangeNat ((comm k A).obj c).1 ((LinearModuleEnd.monoidal k A).tensorObj (restObj X) G) x)
      ((A.actBy c).mapSquare ((exchange X.obj.1 G).naturality x)))
    (restSquare X G c m).hom (restSquare X G c m').hom := by
  have h := actionSquare_naturality (X.braiding.app ((comm k A).obj c)).hom G x
  have h₁ := (exchangeSplit_naturality ((comm k A).obj c).1 (restObj X) G x).comp
    ((backCross_object X c (G.1.map x)).whiskerLeft
      ((restObj X).1.toPseudofunctor.mapSquare (exchangeNat ((comm k A).obj c).1 G x)))
  have h₂ := (exchangeSplit_naturality ((comm k A).obj c).1 G (restObj X) x).comp
    ((SquareComm.map G.1.toPseudofunctor (backCross_object X c x)).whiskerRight
      (exchangeNat ((comm k A).obj c).1 G ((restObj X).1.map x)))
  refine squareComm_turnSplit (E := M) h₁ h₂ ?_
  exact (congrArg₂ (fun p q ↦ SquareComm (pasteNat _ p) (pasteNat q _) _ _)
    (exchangeNat_composite X.obj.1 ((comm k A).obj c).1 G x)
    (exchangeNat_composite ((comm k A).obj c).1 X.obj.1 G x)).mp h

/-- The squares with the actions are natural in the acting object. -/
theorem restSquare_action {c c' : C} (f : c ⟶ c') (m : M) : SquareComm
    (pasteNat ((exchange X.obj.1 G).naturality ((actTrans A f).app m))
      (actionSquare ((comm k A).map f).hom
        ((LinearModuleEnd.monoidal k A).tensorObj G (restObj X)) m))
    (pasteNat
      (actionSquare ((comm k A).map f).hom
        ((LinearModuleEnd.monoidal k A).tensorObj (restObj X) G) m)
      ((actTrans A f).naturality ((exchange X.obj.1 G).app m)).symm)
    (restSquare X G c m).hom (restSquare X G c' m).hom := by
  have h₁ := (actionSquare_split ((comm k A).map f).hom (restObj X) G m).comp
    ((backCross_action X f (G.1.obj m)).whiskerLeft
      ((restObj X).1.toPseudofunctor.mapSquare (actionSquare ((comm k A).map f).hom G m)))
  have h₂ := (actionSquare_split ((comm k A).map f).hom G (restObj X) m).comp
    ((SquareComm.map G.1.toPseudofunctor (backCross_action X f m)).whiskerRight
      (actionSquare ((comm k A).map f).hom G ((restObj X).1.obj m)))
  exact squareComm_turnSplit (E := M) h₁ h₂
    (squareComm_natSquare X.braiding.squares ((comm k A).map f) G m)

section Pair

variable (a b : C) (m : M)

/-- The splitting of the first end of the squares with two actions. -/
theorem core_restSquare_first :
    splitComposite (F := A.actBy a)
        (exchangeSplit ((comm k A).obj b).1 (restObj X) G m ≪≫
          whiskerLeftIso _ (backCross X b (G.1.obj m)))
        (exchangeSplit ((comm k A).obj a).1 (restObj X) G (A.actObj b m) ≪≫
          whiskerLeftIso _ (backCross X a (G.1.obj (A.actObj b m))))
        (crossObject X a (backApp G b m)) (X.obj.1.mapComp _ _).symm =
      exchangeSplit (((comm k A).obj b).1.comp ((comm k A).obj a).1) (restObj X) G m ≪≫
        whiskerLeftIso _ (backPair X a b (G.1.obj m)) := by
  rw [exchangeSplit_composite]
  exact splitComposite_second (D := M) (E := M) (A.actBy a)
    (exchangeSplit ((comm k A).obj b).1 (restObj X) G m)
    (exchangeSplit ((comm k A).obj a).1 (restObj X) G (A.actObj b m))
    (exchangeNat ((comm k A).obj a).1 (restObj X) (backApp G b m))
    ((restObj X).1.mapComp _ _).symm (backCross X b (G.1.obj m))
    (backCross X a (G.1.obj (A.actObj b m))) (backCross X a (A.actObj b (G.1.obj m)))
    (crossObject X a (backApp G b m)) (backCross_object X a (backApp G b m))

/-- The splitting of the second end of the squares with two actions. -/
theorem core_restSquare_second :
    splitComposite (F := A.actBy a)
        (exchangeSplit ((comm k A).obj b).1 G (restObj X) m ≪≫
          whiskerRightIso (G.1.map₂Iso (backCross X b m)) _)
        (exchangeSplit ((comm k A).obj a).1 G (restObj X) (A.actObj b m) ≪≫
          whiskerRightIso (G.1.map₂Iso (backCross X a (A.actObj b m))) _)
        (exchangeNat ((comm k A).obj a).1 G (crossApp X b m)) (G.1.mapComp _ _).symm =
      exchangeSplit (((comm k A).obj b).1.comp ((comm k A).obj a).1) G (restObj X) m ≪≫
        whiskerRightIso (G.1.map₂Iso (backPair X a b m)) _ := by
  rw [exchangeSplit_composite]
  exact splitComposite_first (D := M) (E := M) (A.actBy a)
    (exchangeSplit ((comm k A).obj b).1 G (restObj X) m)
    (exchangeSplit ((comm k A).obj a).1 G (restObj X) (A.actObj b m))
    (exchangeNat ((comm k A).obj a).1 G (backApp (restObj X) b m))
    (G.1.mapComp _ _).symm (G.1.map₂Iso (backCross X b m))
    (G.1.map₂Iso (backCross X a (A.actObj b m)))
    (G.1.map₂Iso ((A.actBy a).map₂Iso (backCross X b m)))
    (exchangeNat ((comm k A).obj a).1 G (crossApp X b m))
    (exchangeNat_map₂ ((comm k A).obj a).1 G (backCross X b m).hom)
    (G.1.map₂Iso (backPair X a b m)) (G.1.mapComp _ _).symm
    (core_mapComp_both (P := M) (Q := M) G.1.toPseudofunctor
      (backCross X a (A.actObj b m)) ((A.actBy a).map₂Iso (backCross X b m)))

/-- The squares with two actions in succession are those with their composite. -/
theorem restSquare_pair :
    pasteNat (restSquare X G a (A.actObj b m)) ((A.actBy a).mapSquare (restSquare X G b m)) =
      turnSplit (E := M) (exchangeSplit (((comm k A).obj b).1.comp ((comm k A).obj a).1)
          (restObj X) G m ≪≫ whiskerLeftIso _ (pairCross X a b (G.1.obj m)))
        (actionSquare (X.braiding.app ((OppEnd.monoidal k (evalModule k A)).tensorObj
          ((comm k A).obj a) ((comm k A).obj b))).hom G m)
        (exchangeSplit (((comm k A).obj b).1.comp ((comm k A).obj a).1) G (restObj X) m ≪≫
          whiskerRightIso (G.1.map₂Iso (pairCross X a b m)) _) := by
  have hL := actionSquare_splitIso
    (X.braiding.monoidality ((comm k A).obj a) ((comm k A).obj b)) G m
  rw [actionSquare_pre, actionSquare_post] at hL
  have H := turnSplit_composite (D := M) (E := M) (A.actBy a)
    (crossObject X a (backApp G b m))
    (exchangeSplit ((comm k A).obj a).1 (restObj X) G (A.actObj b m) ≪≫
      whiskerLeftIso _ (backCross X a (G.1.obj (A.actObj b m))))
    (exchangeSplit ((comm k A).obj b).1 (restObj X) G m ≪≫
      whiskerLeftIso _ (backCross X b (G.1.obj m)))
    (exchangeSplit ((comm k A).obj a).1 G (restObj X) (A.actObj b m) ≪≫
      whiskerRightIso (G.1.map₂Iso (backCross X a (A.actObj b m))) _)
    (exchangeSplit ((comm k A).obj b).1 G (restObj X) m ≪≫
      whiskerRightIso (G.1.map₂Iso (backCross X b m)) _)
    (exchangeNat ((comm k A).obj a).1 G (crossApp X b m)) (X.obj.1.mapComp _ _) (G.1.mapComp _ _)
    (actionSquare (X.braiding.app ((comm k A).obj a)).hom G (A.actObj b m))
    (actionSquare (X.braiding.app ((comm k A).obj b)).hom G m)
    (core_restSquare_first X G a b m) (core_restSquare_second X G a b m)
    (G.1.map₂Iso (splitIso k (evalModule k A)
      (X.braiding.monoidality ((comm k A).obj a) ((comm k A).obj b)) m))
    (splitIso k (evalModule k A)
      (X.braiding.monoidality ((comm k A).obj a) ((comm k A).obj b)) (G.1.obj m)) hL
  exact H.trans (congrArg₂ (fun p q ↦ turnSplit (E := M) p _ q)
    (core_trans_whiskerLeft (Q := M) _ _ _)
    (core_trans_mapWhisker (P := M) (Q := M) G.1.toPseudofunctor _ _ _))

/-- The square with the action of a tensor product is pasted from those with the factors. -/
theorem restSquare_tensor : SquareComm
    (pasteNat ((exchange X.obj.1 G).naturality ((pairTrans A a b).app m))
      (actionSquare (pairPass k A a b).hom
        ((LinearModuleEnd.monoidal k A).tensorObj G (restObj X)) m))
    (pasteNat
      (actionSquare (pairPass k A a b).hom
        ((LinearModuleEnd.monoidal k A).tensorObj (restObj X) G) m)
      ((pairTrans A a b).naturality ((exchange X.obj.1 G).app m)).symm)
    (pasteNat (restSquare X G a (A.actObj b m)) ((A.actBy a).mapSquare (restSquare X G b m))).hom
    (restSquare X G (MC.tensorObj a b) m).hom := by
  have h₁ := (actionSquare_split (pairPass k A a b).hom (restObj X) G m).comp
    ((squareComm_pairCross X a b (G.1.obj m)).whiskerLeft
      ((restObj X).1.toPseudofunctor.mapSquare (actionSquare (pairPass k A a b).hom G m)))
  have h₂ := (actionSquare_split (pairPass k A a b).hom G (restObj X) m).comp
    ((SquareComm.map G.1.toPseudofunctor (squareComm_pairCross X a b m)).whiskerRight
      (actionSquare (pairPass k A a b).hom G ((restObj X).1.obj m)))
  rw [restSquare_pair]
  exact squareComm_turnSplit (E := M) h₁ h₂
    (squareComm_natSquare X.braiding.squares (pairPass k A a b) G m)

end Pair

/-- **The exchange with an endofunctor commutes with the actions of the objects.** -/
theorem commutesWithAction_exchange : CommutesWithAction
    (F := (LinearModuleEnd.monoidal k A).tensorObj (restObj X) G)
    (G := (LinearModuleEnd.monoidal k A).tensorObj G (restObj X)) (exchange X.obj.1 G)
    (restSquare X G) where
  object c _ _ x := restSquare_object X G c x
  action f m := restSquare_action X G f m
  tensor a b m := restSquare_tensor X G a b m

end FurtherProofs.EmergentFermions

end
