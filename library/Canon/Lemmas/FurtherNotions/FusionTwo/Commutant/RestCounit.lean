/-
The image of a restored half-braided endofunctor is the given endofunctor.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.PaddedSquare
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestHalfBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeFunctor

/-!
# The image of a restored half-braided endofunctor

A half-braided endofunctor of a module 2-category is a module 2-functor over the endofunctors, its
image. The image of a restored half-braided endofunctor is the given endofunctor over the
endofunctors. The identity commutes with the half-braidings with all endofunctors that exchange with
the restored one.

* `FurtherNotions.FusionTwo.restCounit`: the identity, as a module transformation.
* `FurtherNotions.FusionTwo.restCellApp_natural`, `FurtherNotions.FusionTwo.restCellApp_module`: it commutes
  with the half-braidings.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory (pasteNat idNat)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The exchange of the image. -/
theorem exchangeNat_restHalfBraided (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    exchangeNat (sharpFunctor (restHalfBraided X)) G x = exchangeNat X.obj.1 G x :=
  exchangeNat_sharpFunctor (restHalfBraided X) G x

/-- The exchange of the image with a transformation. -/
theorem exchangeSquare_restHalfBraided {G G' : LinearModuleEnd k A} (θ : G ⟶ G') (m : M) :
    exchangeSquare (sharpFunctor (restHalfBraided X)) θ m = exchangeSquare X.obj.1 θ m :=
  (exchangeSquare_sharpFunctor (restHalfBraided X) θ m).trans (swapSquare_restNat X θ m)

/-- The exchange of the image with a composite. -/
theorem exchangeSplit_restHalfBraided (G H : LinearModuleEnd k A) (m : M) :
    exchangeSplit (sharpFunctor (restHalfBraided X)) G H m = exchangeSplit X.obj.1 G H m :=
  (exchangeSplit_sharpFunctor (restHalfBraided X) G H m).trans (swapSplit_restSplit X H G m)

/-- The identity of the image, as a module transformation to the given endofunctor. -/
def restCounit : sharpObj (restHalfBraided X) ⟶ X.obj :=
  InducedBicategory.mkHom (transformationOfComparison
    (F := sharpFunctor (restHalfBraided X)) (G := X.obj.1) (𝟙 X.obj.1.toPseudofunctor)
    (ModuleTwoFunctor.Transformation.comparison (𝟙 X.obj.1))
    ((comparisonNatural_iff (P := sharpFunctor (restHalfBraided X)) (Q := X.obj.1) _).2
      ⟨fun G m m' x ↦ by
        rw [exchangeNat_restHalfBraided]
        exact ((comparisonNatural_iff (P := X.obj.1) (Q := X.obj.1) _).1
          (ModuleTwoFunctor.Transformation.comparison_naturality (𝟙 X.obj.1))).1 G x,
      fun η m ↦ by
        rw [exchangeSquare_restHalfBraided]
        exact ((comparisonNatural_iff (P := X.obj.1) (Q := X.obj.1) _).1
          (ModuleTwoFunctor.Transformation.comparison_naturality (𝟙 X.obj.1))).2 η m⟩)
    ((comparisonAssoc_iff (P := sharpFunctor (restHalfBraided X)) (Q := X.obj.1) _).2
      fun G H m ↦ by
        rw [exchangeSplit_restHalfBraided]
        exact actionSquare_split (𝟙 X.obj.1) G H m))

/-- Its squares are unitors. -/
theorem actionSquare_restCounit (G : LinearModuleEnd k A) (m : M) :
    actionSquare (restCounit X).hom G m =
      whiskerRightIso (G.1.mapId (X.obj.1.obj m)) (X.obj.1.χApp G m) ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  actionSquare_id X.obj.1 G m

variable {X} {Y : LinearModuleEnd k (evalModule k A)} (r : RestExchange X Y)

/-- The cell of an exchange over the identity. -/
def restCellApp (m : M) :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (restCounit X) (𝟙 Y) ≫
        X.braiding.app Y).hom.trans.app m ≅
      (passMap (restHalfBraided X) Y ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) (restCounit X)).hom.trans.app m :=
  whiskerRightIso (OppEnd.readRight k (evalModule k A) (restCounit X) Y m) _ ≪≫
    padSquare (Y.1.mapId (X.obj.1.obj m)) (r m) ≪≫
    whiskerLeftIso _ (OppEnd.readLeft k (evalModule k A) Y (restCounit X) m).symm

/-- It is natural in the object. -/
theorem restCellApp_natural (hr : ∀ {m m' : M} (x : m ⟶ m'), SquareComm
      (exchangeNat Y.1 (restObj X) x) ((X.braiding.app Y).hom.trans.naturality x) (r m).hom
        (r m').hom) {m m' : M} (x : m ⟶ m') :
    SquareComm (((OppEnd.monoidal k (evalModule k A)).tensorHom (restCounit X) (𝟙 Y) ≫
        X.braiding.app Y).hom.trans.naturality x)
      ((passMap (restHalfBraided X) Y ≫ (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y)
        (restCounit X)).hom.trans.naturality x)
      (restCellApp r m).hom (restCellApp r m').hom :=
  ((squareComm_readRight k (evalModule k A) (restCounit X) Y x).whiskerRight _).comp
    ((padSquare_squareComm (hr x) (squareComm_mapSquare_idNat Y.1.toPseudofunctor
      (X.obj.1.map x))).comp ((SquareComm.inv _ _ (squareComm_readLeft k (evalModule k A) Y
        (restCounit X) x)).whiskerLeft _))

/-- The square of the passing is that of the half-braiding, with the exchange in its place. -/
theorem actionSquare_passMap_rest (hr : ∀ (G : LinearModuleEnd k A) (m : M),
      exchangeSquare Y.1 (restBraid X G) m = restPass r G m) (G : LinearModuleEnd k A) (m : M) :
    actionSquare (passMap (restHalfBraided X) Y).hom G m = restSquare r G m := by
  have h : invertSquare (exchangedSquare Y.1 (restBraid X G) m) = restSquare r G m := by
    unfold exchangedSquare
    rw [hr]
    exact invertSquare_restPass r G m
  exact (actionSquare_passMap (restHalfBraided X) Y G m).trans h

/-- It makes a module modification. -/
theorem restCellApp_module (hr : ∀ (G : LinearModuleEnd k A) (m : M),
      exchangeSquare Y.1 (restBraid X G) m = restPass r G m) (G : LinearModuleEnd k A) (m : M) :
    LegsComm (x := X.obj.1.χApp G (Y.1.obj m) ≫ X.obj.1.map (Y.1.χApp G m))
      (x' := Y.1.χApp G (X.obj.1.obj m) ≫ Y.1.map (X.obj.1.χApp G m))
      (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (restCounit X) (𝟙 Y) ≫
        X.braiding.app Y).hom G m)
      (actionSquare (passMap (restHalfBraided X) Y ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) (restCounit X)).hom G m)
      (G.1.map₂ (restCellApp r m).hom) (restCellApp r (G.1.obj m)).hom := by
  let e := X.obj.1.χApp G (Y.1.obj m) ≫ X.obj.1.map (Y.1.χApp G m)
  let d := Y.1.χApp G (X.obj.1.obj m) ≫ Y.1.map (X.obj.1.χApp G m)
  have hS : LegsComm (x := e) (x' := e)
      (pasteNat (actionSquare (restCounit X).hom G (Y.1.obj m))
        ((restCounit X).hom.trans.naturality (Y.1.χApp G m)).symm)
      (λ_ e ≪≫ (ρ_ e).symm) (G.1.mapId _).hom (𝟙 _) := by
    rw [actionSquare_restCounit]
    exact legsComm_pasteNat_unit (Q := M) (G.1.mapId (X.obj.1.obj (Y.1.obj m)))
      (X.obj.1.χApp G (Y.1.obj m)) (X.obj.1.map (Y.1.χApp G m))
  have hU : LegsComm (x := d) (x' := d)
      (pasteNat (exchangeNat Y.1 G ((restCounit X).hom.trans.app m))
        (Y.1.toPseudofunctor.mapSquare (actionSquare (restCounit X).hom G m)))
      (λ_ d ≪≫ (ρ_ d).symm) (G.1.map₂ (Y.1.mapId _).hom ≫ (G.1.mapId _).hom)
        (Y.1.mapId _).hom := by
    have h₁ : LegsComm (actionSquare (restCounit X).hom G m)
        (λ_ (X.obj.1.χApp G m) ≪≫ (ρ_ _).symm) (G.1.mapId _).hom (𝟙 _) := by
      rw [actionSquare_restCounit]
      exact legsComm_unit (Q := M) (G.1.mapId (X.obj.1.obj m)) (X.obj.1.χApp G m)
    exact ((LegsComm.pasteNat (exchangeNat_id Y.1 G (X.obj.1.obj m))
      (Y.1.toPseudofunctor.mapSquare_legsComm h₁)).comp
        (legsComm_idOver_mapSquare_unit (R := M) (Q := M) Y.1.toPseudofunctor _ _)).of_eq
          (Category.comp_id _) ((congrArg (· ≫ _) (Y.1.map₂_id _)).trans (Category.id_comp _))
  have hT : LegsComm (x := e) (x' := d) (actionSquare (passMap (restHalfBraided X) Y).hom G m)
      (actionSquare (X.braiding.app Y).hom G m) (G.1.map₂ (r m).hom) (r (G.1.obj m)).hom := by
    rw [actionSquare_passMap_rest r hr]
    exact legsComm_restSquare r G m
  exact (core_legsRead_iff (D := M) (E := M) G.1.toPseudofunctor (e := e) (e₁ := e) (e₁' := d)
    (e₂ := d) (actionSquare_comp _ (X.braiding.app Y).hom G m)
    (actionSquare_tensorRight (restCounit X) Y G m)
    (actionSquare_tensorLeft Y (restCounit X) G m)
    (actionSquare_comp (passMap (restHalfBraided X) Y).hom _ G m)).2
      (padSquare_legsComm (R := M) (Q := M) G.1.toPseudofunctor hS hU hT)

end FurtherNotions.FusionTwo

end
