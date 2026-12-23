/-
The unit of the Drinfeld centre of the endofunctors of a module 2-category.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.IdentityCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorReading

/-!
# The unit of the centre of the endofunctors

The identity endofunctor of a module 2-category is the unit of the Drinfeld centre of its
endofunctors: both unitors are 1-morphisms of the centre, and so is their comparison `μ`. The cells
over the unitors and the associators are unit squares, along which trivialised 2-morphisms are
compatible.

* `FurtherProofs.EmergentFermions.mu_cellCompatible_oppEnd`: the comparison of the unitors.
* `FurtherProofs.EmergentFermions.centreUnitOppEnd`: the unit of the centre.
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
  {a b c : LinearModuleEnd k A} (h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a)
  (g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b)
  (l : BraidFamily (OppEnd.monoidal k A).toTensorAssociator c)

section Squares

variable (X : LinearModuleEnd k A) (m : M)

/-- The cell over an identity is a unit square. -/
theorem isUnitSquare_idCell :
    IsUnitSquare (Q := M) (cellSquare k A (idCell h) X m).inv (𝟙 _)
      (Iso.refl (𝟙 (a.1.obj (X.1.obj m))))
      (trivMap X.1.toPseudofunctor (Iso.refl (𝟙 (a.1.obj m)))) := by
  rw [cellSquare_idCell]
  exact core_isUnitSquare_idOver (Q := M) X.1.toPseudofunctor _

/-- The cell over the left unitor is a unit square. -/
theorem isUnitSquare_leftUnitorCell :
    IsUnitSquare (Q := M) (cellSquare k A (leftUnitorCell (OppEnd.monoidal k A) h) X m).inv
      (readUnitFamilyLeft k A h X m).hom (Iso.refl (𝟙 (a.1.obj (X.1.obj m))))
      (trivMap X.1.toPseudofunctor (Iso.refl (𝟙 (a.1.obj m)))) := by
  rw [cellSquare_leftUnitorCell]
  exact (core_isUnitSquare_conj (Q := M) X.1.toPseudofunctor (readUnitFamilyLeft k A h X m)
    (Iso.refl _)).of_eq rfl (Category.comp_id _)

/-- The cell over the right unitor is a unit square. -/
theorem isUnitSquare_rightUnitorCell :
    IsUnitSquare (Q := M) (cellSquare k A (rightUnitorCell (OppEnd.monoidal k A) h) X m).inv
      (readUnitFamilyRight k A h X m).hom (Iso.refl (𝟙 (a.1.obj (X.1.obj m))))
      (trivMap X.1.toPseudofunctor (Iso.refl (𝟙 (a.1.obj m)))) := by
  rw [cellSquare_rightUnitorCell]
  exact (core_isUnitSquare_conj (Q := M) X.1.toPseudofunctor (readUnitFamilyRight k A h X m)
    (Iso.refl _)).of_eq rfl (Category.comp_id _)

/-- The cell over an associator is a unit square. -/
theorem isUnitSquare_associatorCell :
    IsUnitSquare (Q := M)
      (cellSquare k A (associatorCell (OppEnd.monoidal k A).pentagonator h g l) X m).inv
      ((readFamilyLeft k A h g l X m).hom ≫ (readFamilyRight k A h g l X m).inv)
      (Iso.refl (𝟙 (a.1.obj (b.1.obj (c.1.obj (X.1.obj m))))))
      (trivMap X.1.toPseudofunctor (Iso.refl (𝟙 (a.1.obj (b.1.obj (c.1.obj m)))))) := by
  rw [cellSquare_associatorCell]
  exact core_isUnitSquare_conj (Q := M) X.1.toPseudofunctor (readFamilyLeft k A h g l X m)
    (readFamilyRight k A h g l X m)

end Squares

/-- **The comparison of the unitors is a 2-morphism of the centre.** -/
theorem mu_cellCompatible_oppEnd :
    CellCompatible (tensorCell (rightUnitorCell (OppEnd.monoidal k A) h) (idCell g))
      (HigherFusion.compCell
        (associatorCell (OppEnd.monoidal k A).pentagonator h
          (b := (OppEnd.monoidal k A).tensorUnit.unit) (unitBraid (OppEnd.monoidal k A)).app g)
        (tensorCell (idCell h) (leftUnitorCell (OppEnd.monoidal k A) g)))
      ((OppEnd.monoidal k A).twoUnitors.mu a b).hom := by
  refine cellCompatible_of_overCell k A fun X m => ?_
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let i : BraidFamily U.toTensorAssociator I := (unitBraid U).app
  have h₁ := core_isUnitSquare_tensor (Q := M)
    (S₁ := (U.tensorObj a I).1.toPseudofunctor.mapSquare (cellSquare k A (idCell g) X m))
    (N := (U.tensorUnit.rApp a).hom.trans.naturality ((g X).hom.trans.app m))
    (N' := (tensorFamily h i X).hom.trans.naturality ((𝟙 b : b ⟶ b).hom.trans.app m))
    (S₂ := cellSquare k A (rightUnitorCell U h) X (b.1.obj m)) (μ := X.1.mapComp _ _)
    (readTensorFamily k A (tensorFamily h i) g X m) (readTensorFamily k A h g X m)
    (core_isUnitSquare_mapSquare (Q := M) (U.tensorObj a I).1.toPseudofunctor
      (isUnitSquare_idCell k A g X m))
    (IsUnitSquare.refl (Q := M) _)
    (core_isUnitSquare_naturality (P := M) (tensorFamily h i X).hom.trans
      (Iso.refl (𝟙 (b.1.obj m))))
    (isUnitSquare_rightUnitorCell k A h X (b.1.obj m))
    (IsTriv.mapComp_hom (Q := M) X.1.toPseudofunctor)
  have h₂ := core_isUnitSquare_tensor (Q := M)
    (S₁ := a.1.toPseudofunctor.mapSquare (cellSquare k A (leftUnitorCell U g) X m))
    (N := (𝟙 a : a ⟶ a).hom.trans.naturality ((g X).hom.trans.app m))
    (N' := (h X).hom.trans.naturality ((U.tensorUnit.lApp b).hom.trans.app m))
    (S₂ := cellSquare k A (idCell h) X (b.1.obj m)) (μ := X.1.mapComp _ _)
    (readTensorFamily k A h (tensorFamily i g) X m) (readTensorFamily k A h g X m)
    (core_isUnitSquare_mapSquare (Q := M) a.1.toPseudofunctor
      (isUnitSquare_leftUnitorCell k A g X m))
    (IsUnitSquare.refl (Q := M) _)
    (core_isUnitSquare_naturality (P := M) (h X).hom.trans (Iso.refl (𝟙 (b.1.obj m))))
    (isUnitSquare_idCell k A h X (b.1.obj m)) (IsTriv.mapComp_hom (Q := M) X.1.toPseudofunctor)
  have h₃ := core_isUnitSquare_compOver (Q := M) X.1.toPseudofunctor
    (isUnitSquare_associatorCell k A h i g X m) (h₂.of_eq (congrArg Iso.inv
      (cellSquare_tensorCell k A (idCell h) (leftUnitorCell U g) X m)) rfl)
  exact core_legsComm_of_isUnitSquare (Q := M)
    (h₁.of_eq (congrArg Iso.inv
        (cellSquare_tensorCell k A (rightUnitorCell U h) (idCell g) X m))
      (core_familyMu (Q := M) a.1.toPseudofunctor (readTensorFamily k A (tensorFamily h i) g X m)
        (readTensorFamily k A h i X (b.1.obj m)) (readTensorFamily k A h g X m)
        (readTensorFamily k A h (tensorFamily i g) X m) (readTensorFamily k A i g X m)
        (readUnitBraid k A X (b.1.obj m)) (PrelaxFunctor.map₂_id _ _)))
    (h₃.of_eq (congrArg Iso.inv (cellSquare_compCell k A _ _ X m)) rfl)
    (core_isTriv_of_eq (Q := M) (twoUnitors_mu_cellApp k A a b (X.1.obj m)))
    (IsTriv.map₂ X.1.toPseudofunctor
      (core_isTriv_of_eq (Q := M) (twoUnitors_mu_cellApp k A a b m)))

/-- The identity endofunctor with its half-braiding, as the unit of the centre. -/
def centreUnitOppEnd : CentreUnit (OppEnd.monoidal k A) where
  braiding := unitHalfBraiding k A
  left g := leftUnitorCell (OppEnd.monoidal k A) g.app
  left_natural g := leftUnitorCell_cellNatural (OppEnd.monoidal k A) g.squares
  left_monoidal g := leftUnitorCell_cellMonoidal k A g.monoidality
  left_square f := cellCompatible_lNat (OppEnd.monoidal k A) f.cell
  right g := rightUnitorCell (OppEnd.monoidal k A) g.app
  right_natural g := rightUnitorCell_cellNatural (OppEnd.monoidal k A) g.squares
  right_monoidal g := rightUnitorCell_cellMonoidal k A g.monoidality
  right_square f := cellCompatible_rNat (OppEnd.monoidal k A) f.cell
  mu h g := mu_cellCompatible_oppEnd k A h.app g.app

/-- **The identity endofunctor is the unit of the centre.** -/
theorem exists_centreUnit_oppEnd : Nonempty (CentreUnit (OppEnd.monoidal k A)) :=
  ⟨centreUnitOppEnd k A⟩

end FurtherProofs.EmergentFermions
