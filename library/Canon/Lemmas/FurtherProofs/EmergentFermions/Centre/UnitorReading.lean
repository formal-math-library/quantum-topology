/-
The cells over the unitors of the endofunctors of a module 2-category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.AssociatorMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitFamilies
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitHalfBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorCells

/-!
# The unitors in the centre of the endofunctors

The unitors of the endofunctors of a module 2-category have identity components, so the cells over
them read as identity squares. Therefore they are monoidal.

* `FurtherProofs.EmergentFermions.readUnitFamilyRight`,
  `FurtherProofs.EmergentFermions.readUnitFamilyLeft`: composites with the half-braiding of the
  unit.
* `FurtherProofs.EmergentFermions.cellSquare_rightUnitorCell`,
  `FurtherProofs.EmergentFermions.cellSquare_leftUnitorCell`: the cells are identity squares.
* `FurtherProofs.EmergentFermions.rightUnitorCell_cellMonoidal`,
  `FurtherProofs.EmergentFermions.leftUnitorCell_cellMonoidal`: the cells are monoidal.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

section Comparisons

variable (a X : LinearModuleEnd k A) (m : M)

/-- The comparison of the left unitors with the associator is trivialised. -/
theorem isTriv_lambda :
    IsTriv (Q := M) (cellApp k A ((OppEnd.monoidal k A).twoUnitors.lambda a X).hom m)
      (readRight k A ((OppEnd.monoidal k A).tensorUnit.lApp a) X m)
      (trivComp (Q := M) (readAssoc k A (OppEnd.monoidal k A).tensorUnit.unit a X m)
        (Iso.refl (𝟙 _))) :=
  core_isTriv_congr (Q := M) (core_isTriv_of_eq (Q := M) (twoUnitors_lambda_cellApp k A a X m))
    ((Iso.ext (core_trivFirst (Q := M) (PrelaxFunctor.map₂_id _ _)
      (((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit a).1.mapId
        (X.1.obj m)) (Iso.refl _))).symm.trans (Iso.trans_refl _)) rfl

/-- The comparison of the right unitor with the left unitor is trivialised. -/
theorem isTriv_mu :
    IsTriv (Q := M) (cellApp k A ((OppEnd.monoidal k A).twoUnitors.mu a X).hom m)
      (readRight k A ((OppEnd.monoidal k A).tensorUnit.rApp a) X m)
      (trivComp (Q := M) (readAssoc k A a (OppEnd.monoidal k A).tensorUnit.unit X m)
        (readLeft k A a ((OppEnd.monoidal k A).tensorUnit.lApp X) m ≪≫
          trivMap a.1.toPseudofunctor (Iso.refl (𝟙 _)))) :=
  core_isTriv_congr (Q := M) (core_isTriv_of_eq (Q := M) (twoUnitors_mu_cellApp k A a X m))
    ((Iso.ext (core_trivFirst (Q := M) (PrelaxFunctor.map₂_id _ _)
      (((OppEnd.monoidal k A).tensorObj a (OppEnd.monoidal k A).tensorUnit.unit).1.mapId
        (X.1.obj m)) (Iso.refl _))).symm.trans (Iso.trans_refl _))
    (congrArg (trivComp (Iso.refl _)) (Iso.ext (core_trivSecond (Q := M) rfl)).symm)

/-- The comparison of the right unitors with the associator is trivialised. -/
theorem isTriv_rho :
    IsTriv (Q := M) (cellApp k A ((OppEnd.monoidal k A).twoUnitors.rho a X).hom m)
      (Iso.refl (𝟙 _))
      (trivComp (Q := M) (readAssoc k A a X (OppEnd.monoidal k A).tensorUnit.unit m)
        (readLeft k A a ((OppEnd.monoidal k A).tensorUnit.rApp X) m ≪≫
          trivMap a.1.toPseudofunctor (Iso.refl (𝟙 _)))) :=
  core_isTriv_congr (Q := M) (core_isTriv_of_eq (Q := M) (twoUnitors_rho_cellApp k A a X m)) rfl
    (congrArg (trivComp (Iso.refl _)) (Iso.ext (core_trivSecond (Q := M) rfl)).symm)

/-- The change of the right unitor is trivialised. -/
theorem isTriv_rightUnitorChange :
    IsTriv (Q := M) (cellApp k A (rightUnitorChange (OppEnd.monoidal k A) a X).hom m)
      (readRight k A ((OppEnd.monoidal k A).tensorUnit.rApp a) X m)
      (trivComp (Q := M)
        (trivComp (Q := M) (readAssoc k A a (OppEnd.monoidal k A).tensorUnit.unit X m)
          (trivComp (Q := M) (readLeft k A a ((unitBraid (OppEnd.monoidal k A)).app X) m ≪≫
              trivMap a.1.toPseudofunctor (readUnitBraid k A X m))
            (readAssocInv k A a X (OppEnd.monoidal k A).tensorUnit.unit m)))
        (Iso.refl (𝟙 _))) := by
  let U := OppEnd.monoidal k A
  let K := a.1.toPseudofunctor
  refine core_isTriv_changeUnitor (Q := M) (eL := cellIso k A (U.twoUnitors.mu a X) m)
    (s := cellIso k A (leftComp (S := U.toTensorAssociator) a (U.tensorUnit.lApp X) (U.rInv X)) m)
    (u := cellIso k A ((tensorLeftBy U.toTensorAssociator a).mapUnitIso (U.rInvHomId X).symm) m)
    (eR := cellIso k A
      (afterInverse (U.assocCounitIso a X U.tensorUnit.unit) (U.twoUnitors.rho a X)) m)
    (tJ := readLeft k A a (U.rInv X) m ≪≫ trivMap K (readUnitInv k A X m))
    (isTriv_mu k A a X m) ?_ ?_ (core_isTriv_afterInverse (Q := M)
      (c₀ := cellIso k A (U.assocCounitIso a X U.tensorUnit.unit) m)
      (e := cellIso k A (U.twoUnitors.rho a X) m)
      (isTriv_assocCounitIso k A m a X U.tensorUnit.unit) (isTriv_rho k A a X m))
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_leftComp k A a (U.tensorUnit.lApp X) (U.rInv X) m)
        (IsTriv.mapComp_hom (Q := M) (P := M) K)) rfl (core_trivComp_trans (Q := M) _ _ _ _)
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_mapUnitIso_left k A (U.rInvHomId X).symm a m) (e := Iso.refl _)
      (core_isTriv_mapUnit K (IsTriv.inv (η := cellIso k A (U.rInvHomId X) m)
        (isTriv_rInvHomId k A X m)))) (Iso.refl_trans _) (core_trivComp_trans (Q := M) _ _ _ _)

/-- The change of the left unitor is trivialised. -/
theorem isTriv_leftUnitorChange :
    IsTriv (Q := M) (cellApp k A (leftUnitorChange (OppEnd.monoidal k A) a X).hom m)
      (Iso.refl (𝟙 _))
      (trivComp (Q := M)
        (trivComp (Q := M) (readAssocInv k A (OppEnd.monoidal k A).tensorUnit.unit X a m)
          (trivComp (Q := M) (readRight k A ((unitBraid (OppEnd.monoidal k A)).app X) a m ≪≫
              readUnitBraid k A X (a.1.obj m))
            (readAssoc k A X (OppEnd.monoidal k A).tensorUnit.unit a m)))
        (readLeft k A X ((OppEnd.monoidal k A).tensorUnit.lApp a) m ≪≫
          trivMap X.1.toPseudofunctor (Iso.refl (𝟙 _)))) := by
  let U := OppEnd.monoidal k A
  refine core_isTriv_changeUnitor (Q := M)
    (eL := cellIso k A
      (afterInverse (U.assocCounitIso U.tensorUnit.unit X a) (U.twoUnitors.lambda X a)) m)
    (s := cellIso k A (rightComp (S := U.toTensorAssociator) (U.tensorUnit.lApp X) (U.rInv X) a) m)
    (u := cellIso k A ((tensorRightBy U.toTensorAssociator a).mapUnitIso (U.rInvHomId X).symm) m)
    (eR := cellIso k A (U.twoUnitors.mu X a) m)
    (tJ := readRight k A (U.rInv X) a m ≪≫ readUnitInv k A X (a.1.obj m))
    (core_isTriv_afterInverse (Q := M)
      (c₀ := cellIso k A (U.assocCounitIso U.tensorUnit.unit X a) m)
      (e := cellIso k A (U.twoUnitors.lambda X a) m)
      (isTriv_assocCounitIso k A m U.tensorUnit.unit X a) (isTriv_lambda k A X a m))
    ?_ ?_ (isTriv_mu k A X a m)
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_rightComp k A (U.tensorUnit.lApp X) (U.rInv X) a m) (IsTriv.id (Q := M))) rfl
      ((core_trivComp_trans (Q := M) _ _ _ _).trans
        (congrArg (fun e => trivComp (Q := M) e _) (Iso.trans_refl _)))
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_mapUnitIso_right k A (U.rInvHomId X).symm a m) (e := Iso.refl _)
        (IsTriv.inv (η := cellIso k A (U.rInvHomId X) (a.1.obj m))
          (isTriv_rInvHomId k A X (a.1.obj m)))) (Iso.refl_trans _)
      ((core_trivComp_trans (Q := M) _ _ _ _).trans
        (congrArg (trivComp (Q := M) _) (Iso.trans_refl _)))

end Comparisons

variable {a : LinearModuleEnd k A} (g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a)

section Readings

variable (X : LinearModuleEnd k A) (m : M)

/-- The composite half-braiding with that of the unit on the right. -/
def readUnitFamilyRight :
    (tensorFamily g (unitBraid (OppEnd.monoidal k A)).app X).hom.trans.app m ≅
      (g X).hom.trans.app m :=
  readTensorFamily k A g (unitBraid (OppEnd.monoidal k A)).app X m ≪≫
    dropFirst (Q := M) (trivMap a.1.toPseudofunctor (readUnitBraid k A X m))
      ((g X).hom.trans.app m)

/-- The composite half-braiding with that of the unit on the left. -/
def readUnitFamilyLeft :
    (tensorFamily (a := (OppEnd.monoidal k A).tensorUnit.unit)
        (unitBraid (OppEnd.monoidal k A)).app g X).hom.trans.app m ≅ (g X).hom.trans.app m :=
  readTensorFamily k A (a := (OppEnd.monoidal k A).tensorUnit.unit)
      (unitBraid (OppEnd.monoidal k A)).app g X m ≪≫
    dropSecond (Q := M) ((g X).hom.trans.app m) (readUnitBraid k A X (a.1.obj m))

/-- **The cell over the right unitor** reads as an identity square. -/
theorem cellSquare_rightUnitorCell :
    cellSquare k A (rightUnitorCell (OppEnd.monoidal k A) g) X m =
      conjSquare (X.1.toPseudofunctor.idOver ((g X).hom.trans.app m))
        (readUnitFamilyRight k A g X m).symm (Iso.refl ((g X).hom.trans.app m)).symm := by
  let U := OppEnd.monoidal k A
  exact core_conjUnit (Q := M) X.1.toPseudofunctor
    (γ := cellIso k A (rightUnitorCell U g X) m) (E := readUnitFamilyRight k A g X m)
    (core_isUnitSquare_passRight (Q := M) (τ := cellIso k A (rightUnitorChange U a X) m)
      (n := cellIso k A (U.tensorUnit.rNat (g X)) m) (e := cellIso k A (U.twoUnitors.rho X a) m)
      (isTriv_rightUnitorChange k A a X m) (OppEnd.cellApp_rNat k A (g X) m)
      (isTriv_rho k A X a m))

/-- **The cell over the left unitor** reads as an identity square. -/
theorem cellSquare_leftUnitorCell :
    cellSquare k A (leftUnitorCell (OppEnd.monoidal k A) g) X m =
      conjSquare (X.1.toPseudofunctor.idOver ((g X).hom.trans.app m))
        (readUnitFamilyLeft k A g X m).symm (Iso.refl ((g X).hom.trans.app m)).symm := by
  let U := OppEnd.monoidal k A
  exact core_conjUnit (Q := M) X.1.toPseudofunctor
    (γ := cellIso k A (leftUnitorCell U g X) m) (E := readUnitFamilyLeft k A g X m)
    (core_isUnitSquare_passLeft (Q := M) (τ := cellIso k A (U.twoUnitors.lambda a X) m)
      (n := cellIso k A (U.tensorUnit.lNat (g X)) m) (e := cellIso k A (leftUnitorChange U a X) m)
      (isTriv_lambda k A a X m) (OppEnd.cellApp_lNat k A (g X) m)
      (isTriv_leftUnitorChange k A a X m))

end Readings

section Monoidal

variable {g} (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator g X Y)

/-- The monoidality cell of the composite half-braiding with that of the unit on the right. -/
theorem splitIso_readUnitFamilyRight (X Y : LinearModuleEnd k A) (m : M) :
    splitIso k A (tensorMonoidality (OppEnd.monoidal k A).pentagonator R
        (unitMonoidality (OppEnd.monoidal k A)) X Y) m ≪≫
        readComp (readUnitFamilyRight k A g X (Y.1.obj m))
          (X.1.toPseudofunctor.map₂Iso (readUnitFamilyRight k A g Y m)) =
      readUnitFamilyRight k A g ((OppEnd.monoidal k A).tensorObj X Y) m ≪≫
        splitIso k A (R X Y) m :=
  core_splitTwice (Q := M) X.1.toPseudofunctor
    (splitIso_tensorMonoidality k A R (unitMonoidality (OppEnd.monoidal k A)) X Y m)
    (core_mergeFirst (Q := M)
      ((IsTriv.map₂ a.1.toPseudofunctor (isTriv_splitIso_unit k A X Y m)).comp
        (IsTriv.mapComp_hom a.1.toPseudofunctor))
      (core_isUnitSquare_naturality (P := M) (g X).hom.trans (readUnitBraid k A Y m))
      (core_map_dropFirst (Q := M) X.1.toPseudofunctor _ _))

/-- The monoidality cell of the composite half-braiding with that of the unit on the left. -/
theorem splitIso_readUnitFamilyLeft (X Y : LinearModuleEnd k A) (m : M) :
    splitIso k A (tensorMonoidality (OppEnd.monoidal k A).pentagonator
        (unitMonoidality (OppEnd.monoidal k A)) R X Y) m ≪≫
        readComp (readUnitFamilyLeft k A g X (Y.1.obj m))
          (X.1.toPseudofunctor.map₂Iso (readUnitFamilyLeft k A g Y m)) =
      readUnitFamilyLeft k A g ((OppEnd.monoidal k A).tensorObj X Y) m ≪≫
        splitIso k A (R X Y) m := by
  refine core_splitTwice (Q := M) X.1.toPseudofunctor
    (splitIso_tensorMonoidality k A (unitMonoidality (OppEnd.monoidal k A)) R X Y m) ?_
  refine (core_mergeSecond (Q := M) (isTriv_splitIso_unit k A X Y (a.1.obj m))
    (isUnitSquare_unitBraid_naturality k A X ((g Y).hom.trans.app m))
    (core_map_dropSecond (Q := M) X.1.toPseudofunctor _ _)).trans ?_
  exact congrArg (_ ≪≫ ·) (Iso.trans_refl (splitIso k A (R X Y) m))

/-- **The cell over the right unitor is monoidal.** -/
theorem rightUnitorCell_cellMonoidal :
    CellMonoidal (tensorMonoidality (OppEnd.monoidal k A).pentagonator R
        (unitMonoidality (OppEnd.monoidal k A))) R (rightUnitorCell (OppEnd.monoidal k A) g) := by
  refine (cellMonoidal_iff k A _ _ _).2 fun X Y m ↦ ?_
  rw [cellSquare_rightUnitorCell, cellSquare_rightUnitorCell, cellSquare_rightUnitorCell]
  exact core_identitySplit (Q := M) X.1.toPseudofunctor Y.1.toPseudofunctor
    (splitIso_readUnitFamilyRight k A R X Y m) (core_splitRefl (Q := M) X.1.toPseudofunctor _)

/-- **The cell over the left unitor is monoidal.** -/
theorem leftUnitorCell_cellMonoidal :
    CellMonoidal (tensorMonoidality (OppEnd.monoidal k A).pentagonator
        (unitMonoidality (OppEnd.monoidal k A)) R) R (leftUnitorCell (OppEnd.monoidal k A) g) := by
  refine (cellMonoidal_iff k A _ _ _).2 fun X Y m ↦ ?_
  rw [cellSquare_leftUnitorCell, cellSquare_leftUnitorCell, cellSquare_leftUnitorCell]
  exact core_identitySplit (Q := M) X.1.toPseudofunctor Y.1.toPseudofunctor
    (splitIso_readUnitFamilyLeft k A R X Y m) (core_splitRefl (Q := M) X.1.toPseudofunctor _)

end Monoidal

end FurtherProofs.EmergentFermions
