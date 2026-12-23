/-
The exchange of a restored endofunctor with the endofunctors is one over the acting 2-category.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CommutesWithAction

/-!
# The exchange of a restored endofunctor over the acting 2-category

The restored endofunctor exchanges with the actions of objects. So the exchanges with it commute
with the action, and are module transformations over the acting 2-category.

* `FurtherNotions.FusionTwo.restCross`: the exchange with the action of an object.
* `FurtherNotions.FusionTwo.commutesWithAction_restPass`: exchanges commute with the action.
* `FurtherNotions.FusionTwo.restBraid`: the half-braiding of the restored endofunctor.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory (pasteNat)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c a' b' : Q}

/-- Inverses of composites correspond if those of the factors do. -/
theorem core_inverseComp₂ {P : Type u₁} [Bicategory.{w₁, v₁} P] (T : P ⥤ᵖ Q) {o o' : P} {q : Q}
    {x : o ⟶ o'} {y y' : o' ⟶ o} {z : T.obj o' ⟶ q} {t t' : q ⟶ T.obj o'} {η : 𝟙 o ≅ x ≫ y}
    {η' : 𝟙 o ≅ x ≫ y'} {ζ : 𝟙 (T.obj o') ≅ z ≫ t} {ζ' : 𝟙 (T.obj o') ≅ z ≫ t'} {ψ : y ≅ y'}
    {φ : t ≅ t'} (h : InverseCells η η' (Iso.refl x).hom ψ.hom)
    (h' : InverseCells ζ ζ' (Iso.refl z).hom φ.hom) :
    InverseCells (pasteUnit (T.mapUnitIso η) ζ) (pasteUnit (T.mapUnitIso η') ζ')
      (Iso.refl (T.map x ≫ z)).hom (readComp φ (T.map₂Iso ψ)).hom :=
  ((h'.pasteSecond (T.mapUnitIso η)).comp ((h.map T).pasteFirst ζ')).of_eq (by simp)
    (by simp [readComp])

/-- Replacing an end of a square back. -/
theorem core_squareEnd {x y z : a ⟶ b} {x' z' : a' ⟶ b'} {u : a ⟶ a'} {v : b ⟶ b'}
    {K : u ≫ x' ≅ x ≫ v} {n : u ≫ z' ≅ z ≫ v} {j : x ≅ y} {s : z ≅ y} {t : z' ≅ x'}
    (h : SquareComm n (K ≪≫ whiskerRightIso j v) s.hom t.hom) :
    SquareComm n K (s ≪≫ j.symm).hom t.hom := by
  unfold SquareComm at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight] at *
  rw [← reassoc_of% h, hom_inv_whiskerRight, Category.comp_id]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The exchange of the restored endofunctor with the action of an object. -/
def restCross (c : C) : RestExchange X ((comm k A).obj c) := fun m ↦ backCross X c m

/-- The half-braiding corresponds to the exchange. -/
theorem inverseCells_backCross (c : C) (m : M) :
    InverseCells (backUnit (restObj X) c m) (restUnit X c m)
      (Iso.refl ((restObj X).1.χApp c m)).hom (backCross X c m).hom :=
  inverseCells_inverseCell (Q := M) ((restObj X).1.isEquivalence_χApp c m) (restUnit X c m)
    (backUnit (restObj X) c m) (Iso.refl _)

/-- It is natural in the object of the module. -/
theorem restCross_naturality (c : C) {m m' : M} (x : m ⟶ m') :
    SquareComm (exchangeNat ((comm k A).obj c).1 (restObj X) x)
      ((X.braiding.app ((comm k A).obj c)).hom.trans.naturality x) (restCross X c m).hom
      (restCross X c m').hom := by
  have h₁ := isInverseSquare_crossNat X (𝟙 c) x
  rw [crossNat_id] at h₁
  exact inverseCell_squareComm (Q := M) ((restObj X).1.isEquivalence_χApp c m)
    ((restObj X).1.isEquivalence_χApp c m') h₁ (isInverseSquare_backSquare (restObj X) (𝟙 c) x)
    (SquareComm.refl _)

/-- It is natural in the acting object. -/
theorem restCross_action {c c' : C} (f : c ⟶ c') (m : M) :
    SquareComm (actionSquare ((comm k A).map f).hom (restObj X) m)
      (natSquare k (evalModule k A) X.braiding.squares ((comm k A).map f) m) (restCross X c m).hom
      (restCross X c' m).hom :=
  inverseCell_squareComm (Q := M) ((restObj X).1.isEquivalence_χApp c m)
    ((restObj X).1.isEquivalence_χApp c' m) (isInverseSquare_crossAction X f m)
    (isInverseSquare_actPassComparison f (restObj X) m) (SquareComm.refl _)

/-- It is compatible with joining two actions. -/
theorem restCross_pair (a b : C) (m : M) :
    SquareComm (actionSquare (pairPass k A a b).hom (restObj X) m)
      (natSquare k (evalModule k A) X.braiding.squares (pairPass k A a b) m)
      (restTensor (restCross X a) (restCross X b) m).hom
      (restCross X (MC.tensorObj a b) m).hom := by
  have h := core_changeEnds (Q := M) (isInverseSquare_pairPass (restObj X) a b m)
    (isInverseSquare_crossJoin X a b m)
    (isEquivalence_pairEnd (restObj X) a b m) (Iso.refl _) (Iso.refl _)
    (readComp (backCross X a (A.actObj b m)) ((A.actBy a).map₂Iso (backCross X b m)))
    (backCross X (MC.tensorObj a b) m)
    (core_inverseComp₂ (Q := M) (P := M) (A.actBy a) (inverseCells_backCross X b m)
      (inverseCells_backCross X a (A.actObj b m)))
    (inverseCells_backCross X (MC.tensorObj a b) m) (SquareComm.refl _)
  exact core_squareEnd (Q := M) h

/-- **The exchange of the restored endofunctor with an endofunctor commutes with the action.** -/
theorem commutesWithAction_restPass (G : LinearModuleEnd k A) :
    CommutesWithAction (F := (LinearModuleEnd.monoidal k A).tensorObj (restObj X) G)
      (G := (LinearModuleEnd.monoidal k A).tensorObj G (restObj X)) (exchange X.obj.1 G)
      fun c m ↦ restPass (restCross X c) G m where
  object c _ _ x := restPass_naturality (restCross X c) G x (restCross_naturality X c)
  action f m := restPass_square G (restCross_action X f) m
  tensor a b m := by
    have h := restPass_square G (restCross_pair X a b) m
    rw [restPass_tensor (restCross X b) (restCross_naturality X a)] at h
    exact h

/-- **The half-braiding of the restored endofunctor.** -/
def restBraid (G : LinearModuleEnd k A) : (LinearModuleEnd.monoidal k A).tensorObj (restObj X) G ⟶
    (LinearModuleEnd.monoidal k A).tensorObj G (restObj X) :=
  (commutesWithAction_restPass X G).hom

end FurtherNotions.FusionTwo

end
