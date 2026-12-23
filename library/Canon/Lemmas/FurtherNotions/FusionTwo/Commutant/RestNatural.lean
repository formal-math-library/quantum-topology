/-
The half-braiding of a restored endofunctor is natural.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestActions
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpCellLaws

/-!
# The half-braiding of a restored endofunctor is natural

* `FurtherNotions.FusionTwo.restNat`: the naturality of the half-braiding.
* `FurtherNotions.FusionTwo.restTrans`: the half-braiding as a transformation.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory (pasteNat)
open CategoryTheory.Pseudofunctor (OverCell)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

section Squares

variable {X : HalfBraided (OppEnd.monoidal k (evalModule k A))}
  {Y : LinearModuleEnd k (evalModule k A)} {r : RestExchange X Y}
  (hr : ∀ {m m' : M} (x : m ⟶ m'), SquareComm (exchangeNat Y.1 (restObj X) x)
    ((X.braiding.app Y).hom.trans.naturality x) (r m).hom (r m').hom)
  {G G' : LinearModuleEnd k A} (θ : G ⟶ G') (m : M)

include hr

/-- The square is natural in the endofunctor. -/
theorem restSquare_endofunctor :
    SquareComm
      (pasteNat (θ.hom.trans.naturality (Y.1.χApp (restObj X) m)).symm
        (pasteNat (exchangeSquare Y.1 θ (X.obj.1.obj m))
          (Y.1.toPseudofunctor.mapSquare (exchangeSquare X.obj.1 θ m))))
      (pasteNat (pasteNat (exchangeSquare X.obj.1 θ (Y.1.obj m))
          (X.obj.1.toPseudofunctor.mapSquare (exchangeSquare Y.1 θ m)))
        (exchangeNat Y.1 (restObj X) (θ.hom.trans.app m)))
      (restSquare r G m).hom (restSquare r G' m).hom := by
  have h := ((comparisonNatural_iff (P := Y.1.comp X.obj.1) (Q := X.obj.1.comp Y.1)
    (t := (X.braiding.app Y).hom.trans) (X.braiding.app Y).hom.comparison).1
      (X.braiding.app Y).hom.comparison_naturality).2 θ m
  rw [exchangeSquare_composite, exchangeSquare_composite] at h
  have h₁ : SquareComm (θ.hom.trans.naturality (Y.1.χApp (restObj X) m)).symm
      (θ.hom.trans.naturality ((X.braiding.app Y).hom.trans.app m)).symm (G.1.map₂ (r m).hom)
      (G'.1.map₂ (r m).hom) :=
    SquareComm.of_legsComm (θ.hom.trans.naturality_naturality (r m).hom)
  exact (h₁.whiskerRight _).comp
    (h.comp ((SquareComm.inv _ _ (hr (θ.hom.trans.app m))).whiskerLeft _))

/-- The exchange is natural in the endofunctor. -/
theorem restPass_endofunctor :
    Y.1.toPseudofunctor.OverCell
      (Y.1.toPseudofunctor.compOver (exchangeRight Y.1 θ (restObj X) m) (restPass r G' m))
      (Y.1.toPseudofunctor.compOver (restPass r G m) (exchangeLeft Y.1 (restObj X) θ m))
      (exchangeSquare X.obj.1 θ (Y.1.obj m)).hom (exchangeSquare X.obj.1 θ m).hom :=
  (core_overSquare_iff (F := Y.1.toPseudofunctor)).2 (SquareComm.inv (restPass r G m)
    (restPass r G' m) (core_restNatural (Q := M) (restSquare_endofunctor hr θ m)
      (exchangeSplit_left Y.1 (restObj X) θ m) (exchangeSplit_right Y.1 θ (restObj X) m)))

end Squares

variable (X : HalfBraided (OppEnd.monoidal k (evalModule k A))) {G G' : LinearModuleEnd k A}
  (θ : G ⟶ G')

/-- The naturality of the half-braiding, at an object. -/
def restNatApp (m : M) :
    ((LinearModuleEnd.monoidal k A).tensorHom (𝟙 (restObj X)) θ ≫ restBraid X G').hom.trans.app m ≅
      (restBraid X G ≫ (LinearModuleEnd.monoidal k A).tensorHom θ
        (𝟙 (restObj X))).hom.trans.app m :=
  whiskerRightIso (OppEnd.readRight k A θ (restObj X) m) _ ≪≫ exchangeSquare X.obj.1 θ m ≪≫
    whiskerLeftIso _ (OppEnd.readLeft k A (restObj X) θ m).symm

/-- It is natural in the object. -/
theorem restNatApp_natural {m m' : M} (x : m ⟶ m') :
    SquareComm (((LinearModuleEnd.monoidal k A).tensorHom (𝟙 (restObj X)) θ ≫
        restBraid X G').hom.trans.naturality x)
      ((restBraid X G ≫ (LinearModuleEnd.monoidal k A).tensorHom θ
        (𝟙 (restObj X))).hom.trans.naturality x) (restNatApp X θ m).hom (restNatApp X θ m').hom :=
  ((squareComm_readRight k A θ (restObj X) x).whiskerRight _).comp
    ((SquareComm.inv (exchangeSquare X.obj.1 θ m).symm (exchangeSquare X.obj.1 θ m').symm
      ((core_overSquare_iff (F := X.obj.1.toPseudofunctor)).1
        (exchangeSquare_naturality X.obj.1 θ x))).comp
      ((SquareComm.inv _ _ (squareComm_readLeft k A (restObj X) θ x)).whiskerLeft _))

/-- It makes a module modification. -/
theorem restNatApp_module (c : C) (m : M) :
    LegsComm (exchangeSquare ((comm k A).obj c).1
        ((LinearModuleEnd.monoidal k A).tensorHom (𝟙 (restObj X)) θ ≫ restBraid X G') m)
      (exchangeSquare ((comm k A).obj c).1 (restBraid X G ≫
        (LinearModuleEnd.monoidal k A).tensorHom θ (𝟙 (restObj X))) m)
      (restNatApp X θ (A.actObj c m)).hom ((A.actBy c).map₂ (restNatApp X θ m).hom) := by
  let Y := ((comm k A).obj c).1
  have h := restPass_endofunctor (restCross_naturality X c) θ m
  have e (G : LinearModuleEnd k A) : restPass (restCross X c) G m =
      exchangeSquare Y (restBraid X G) m :=
    ((commutesWithAction_restPass X G).exchangeSquare_hom c m).symm
  rw [e, e] at h
  have h₁ := (overCell_exchangeRight Y θ (restObj X) m).whiskerRight (F := Y.toPseudofunctor)
    (exchangeSquare Y (restBraid X G') m)
  have h₂ := OverCell.whiskerLeft (F := Y.toPseudofunctor) (exchangeSquare Y (restBraid X G) m)
    (OverCell.inv (overCell_exchangeLeft Y (restObj X) θ m))
  rw [exchangeSquare_comp, exchangeSquare_comp]
  exact h₁.comp (h.comp h₂)

/-- The naturality of the half-braiding. -/
def restNat : (LinearModuleEnd.monoidal k A).tensorHom (𝟙 (restObj X)) θ ≫ restBraid X G' ≅
    restBraid X G ≫ (LinearModuleEnd.monoidal k A).tensorHom θ (𝟙 (restObj X)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ restNatApp X θ m) fun x ↦ restNatApp_natural X θ x)
    ((isModuleModification_iff_exchangeSquare _).2 fun c m ↦ restNatApp_module X θ c m))

/-- Its squares are the exchange of the given endofunctor. -/
theorem swapSquare_restNat (m : M) :
    swapSquare (P := restObj X) (h := restBraid X) (fun θ ↦ restNat X θ) θ m =
      exchangeSquare X.obj.1 θ m :=
  core_squareRead (Q := M) (OppEnd.readRight k A θ (restObj X) m)
    (OppEnd.readLeft k A (restObj X) θ m) _

/-- The half-braiding as a transformation. -/
def restTrans : tensorLeftBy (LinearModuleEnd.monoidal k A).toTensorAssociator (restObj X) ⟶
    tensorRightBy (LinearModuleEnd.monoidal k A).toTensorAssociator (restObj X) where
  app G := restBraid X G
  naturality θ := restNat X θ
  naturality_naturality {G G' θ θ'} η :=
    (swapSquare_map₂_iff (P := restObj X) (h := restBraid X) (fun θ ↦ restNat X θ) η).2 fun m ↦ by
      rw [swapSquare_restNat, swapSquare_restNat]
      exact exchangeSquare_map₂ X.obj.1 η m
  naturality_id G :=
    (swapSquare_id_iff (P := restObj X) (h := restBraid X) (fun θ ↦ restNat X θ) G).2 fun m ↦ by
      rw [swapSquare_restNat]
      exact exchangeSquare_id X.obj.1 G m
  naturality_comp θ θ' :=
    (swapSquare_comp_iff (P := restObj X) (h := restBraid X) (fun θ ↦ restNat X θ) θ θ').2
      fun m ↦ by
        rw [swapSquare_restNat, swapSquare_restNat, swapSquare_restNat]
        exact exchangeSquare_comp X.obj.1 θ θ' m

end FurtherNotions.FusionTwo

end
