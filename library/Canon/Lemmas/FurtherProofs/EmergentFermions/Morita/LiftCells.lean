/-
The 1-morphism of half-braided endofunctors below a 1-morphism over the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LiftSquares

/-!
# Lifting 1-morphisms back to half-braided endofunctors

A 1-morphism between half-braided endofunctors over the endofunctors comes from a 1-morphism of
endofunctors. This has cells with the endofunctors, given by the squares of the module
transformation, which are natural and monoidal.

* `FurtherProofs.EmergentFermions.liftBack`: the 1-morphism of endofunctors.
* `FurtherProofs.EmergentFermions.liftBackCell`: its cells.
* `FurtherProofs.EmergentFermions.liftBackCell_natural`,
  `FurtherProofs.EmergentFermions.liftBackCell_monoidal`: they are natural and monoidal.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.OppEnd (cellSquare)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {p q p' q' : Q} {F f : p ⟶ q} {G g : p' ⟶ q'}
  {h' : q ⟶ q'} {h : p ⟶ p'}

/-- A cell whose sides are read and put back. -/
theorem core_padSquareBack (r : F ≅ f) (l : G ≅ g) (σ : F ≫ h' ≅ h ≫ G) :
    whiskerRightIso r h' ≪≫ (whiskerRightIso r.symm h' ≪≫ σ ≪≫ whiskerLeftIso h l) ≪≫
      whiskerLeftIso h l.symm = σ := by
  ext
  simp

/-- A square with its sides replaced reads as the square. -/
theorem core_readsPadSquare (r : F ≅ f) (l : G ≅ g) (σ : f ≫ h' ≅ h ≫ g) :
    Reads (whiskerRightIso r h' ≪≫ σ ≪≫ whiskerLeftIso h l.symm).hom (readComp r (Iso.refl h'))
      (readComp (Iso.refl h) l) σ.hom := by
  simp [Reads, readComp]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {X X' : HalfBraided (LinearModuleEnd.monoidal k A)}
  (φ : TwoHalfBraiding.Hom (sharpBraiding X) (sharpBraiding X'))

/-- A cell is recovered from its square. -/
theorem passCellApp_cellSquare (Y : LinearModuleEnd k (evalModule k A)) (m : M) :
    passCellApp Y (cellSquare k (evalModule k A) φ.cell Y m) =
      cellIso k (evalModule k A) (φ.cell Y) m :=
  core_padSquareBack (Q := M) _ _ _

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- The 1-morphism of endofunctors below a 1-morphism of the centre. -/
def liftBack : X.obj ⟶ X'.obj := (commutesWithAction_lift φ).hom

/-- Its cells with the endofunctors, at an object. -/
def liftBackCellApp (G : LinearModuleEnd k A) (m : M) :
    ((LinearModuleEnd.monoidal k A).tensorHom (liftBack φ) (𝟙 G) ≫
        X'.braiding.app G).hom.trans.app m ≅
      (X.braiding.app G ≫
        (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) (liftBack φ)).hom.trans.app m :=
  whiskerRightIso (OppEnd.readLeft k A G (liftBack φ) m) _ ≪≫ actionSquare φ.hom.hom G m ≪≫
    whiskerLeftIso _ (OppEnd.readRight k A (liftBack φ) G m).symm

/-- The cells are natural in the object. -/
theorem liftBackCellApp_natural (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    SquareComm (((LinearModuleEnd.monoidal k A).tensorHom (liftBack φ) (𝟙 G) ≫
        X'.braiding.app G).hom.trans.naturality x)
      ((X.braiding.app G ≫
        (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) (liftBack φ)).hom.trans.naturality x)
      (liftBackCellApp φ G m).hom (liftBackCellApp φ G m').hom := by
  have h := actionSquare_naturality (P := sharpFunctor X) (Q := sharpFunctor X') φ.hom.hom G x
  rw [exchangeNat_sharpFunctor, exchangeNat_sharpFunctor] at h
  exact ((squareComm_readLeft k A G (liftBack φ) x).whiskerRight _).comp
    (h.comp ((SquareComm.inv _ _ (squareComm_readRight k A (liftBack φ) G x)).whiskerLeft _))

/-- The cells read as the squares of the given transformation. -/
theorem reads_liftBackCellApp (G : LinearModuleEnd k A) (m : M) :
    Reads (liftBackCellApp φ G m).hom
      (readComp (OppEnd.readLeft k A G (liftBack φ) m) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readRight k A (liftBack φ) G m))
      (actionSquare φ.hom.hom G m).hom :=
  core_readsPadSquare (Q := M) _ _ _

/-- The cells make a module modification. -/
theorem liftBackCellApp_module (G : LinearModuleEnd k A) (c : C) (m : M) :
    LegsComm (exchangeSquare ((comm k A).obj c).1
        ((LinearModuleEnd.monoidal k A).tensorHom (liftBack φ) (𝟙 G) ≫ X'.braiding.app G) m)
      (exchangeSquare ((comm k A).obj c).1 (X.braiding.app G ≫
        (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) (liftBack φ)) m)
      (liftBackCellApp φ G (A.actObj c m)).hom
      ((A.actBy c).map₂ (liftBackCellApp φ G m).hom) := by
  let Y := (comm k A).obj c
  have hφ : Y.1.toPseudofunctor.OverCell
      (Y.1.toPseudofunctor.compOver (exchangeImage Y.1 G (liftSquare φ c m))
        (passedSquare X' Y.1 G m))
      (Y.1.toPseudofunctor.compOver (passedSquare X Y.1 G m)
        (pasteNat (φ.hom.hom.trans.naturality (Y.1.χApp G m)).symm
          (liftSquare φ c (G.1.obj m))))
      (actionSquare φ.hom.hom G (Y.1.obj m)).hom (actionSquare φ.hom.hom G m).hom := by
    refine (passCellApp_module_iff Y (cellSquare k (evalModule k A) φ.cell Y m)
      (cellSquare k (evalModule k A) φ.cell Y (G.1.obj m)) rfl rfl).1 ?_
    rw [passCellApp_cellSquare, passCellApp_cellSquare]
    exact (isModuleModification_iff _).1 (φ.cell Y).hom.hom.2 G m
  refine (overCell_exchange_iff (liftBack φ) Y.1 G m (reads_liftBackCellApp φ G (Y.1.obj m))
    (reads_liftBackCellApp φ G m)).2 ?_
  have e (m : M) : exchangeSquare Y.1 (liftBack φ) m = liftSquare φ c m :=
    (commutesWithAction_lift φ).exchangeSquare_hom c m
  rw [exchangeAt, e, e]
  exact hφ

/-- Its cells with the endofunctors. -/
def liftBackCell : CellOver (LinearModuleEnd.monoidal k A).toTensorAssociator X.braiding.app
    X'.braiding.app (liftBack φ) := fun G ↦
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ liftBackCellApp φ G m)
      fun x ↦ liftBackCellApp_natural φ G x)
    ((isModuleModification_iff_exchangeSquare _).2 fun c m ↦ liftBackCellApp_module φ G c m))

/-- The squares of the cells are those of the given transformation. -/
theorem endSquareAt_liftBackCell (G : LinearModuleEnd k A) (m : M) :
    endSquareAt (liftBackCell φ G) m = actionSquare φ.hom.hom G m :=
  core_squareRead (Q := M) (OppEnd.readLeft k A G (liftBack φ) m)
    (OppEnd.readRight k A (liftBack φ) G m) _

/-- The cells are natural. -/
theorem liftBackCell_natural :
    CellNatural X.braiding.squares X'.braiding.squares (liftBackCell φ) := by
  intro G G' θ
  refine (cellsCommute_iff_endSquareAt θ _ _).2 fun m ↦ ?_
  have h := ((comparisonNatural_iff (P := sharpFunctor X) (Q := sharpFunctor X')
    (t := φ.hom.hom.trans) φ.hom.hom.comparison).1 φ.hom.hom.comparison_naturality).2 θ m
  rw [exchangeSquare_sharpFunctor, exchangeSquare_sharpFunctor] at h
  rw [endSquareAt_liftBackCell, endSquareAt_liftBackCell]
  exact h

/-- The cells are monoidal. -/
theorem liftBackCell_monoidal :
    CellMonoidal X.braiding.monoidality X'.braiding.monoidality (liftBackCell φ) := by
  intro G H
  refine (cellsPaste_iff_endSquareAt _ _ _).2 fun m ↦ ?_
  have h := actionSquare_split (P := sharpFunctor X) (Q := sharpFunctor X') φ.hom.hom H G m
  rw [exchangeSplit_sharpFunctor, exchangeSplit_sharpFunctor] at h
  rw [endSquareAt_liftBackCell, endSquareAt_liftBackCell, endSquareAt_liftBackCell]
  exact h

end FurtherProofs.EmergentFermions

end
