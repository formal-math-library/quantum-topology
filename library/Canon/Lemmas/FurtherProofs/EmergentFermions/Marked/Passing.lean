/-
The objects that a 1-morphism between half-braided objects passes.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Central

/-!
# Passing a 1-morphism

Let `s : X ⟶ X'` be a 1-morphism between the objects below two half-braided objects of a monoidal
bicategory. An object `y` with a cell over `s` at `y` is one that `s` passes. These objects, with
the 1-morphisms that commute with the cells, are a restriction of the monoidal bicategory, and among
them `s` is a 1-morphism of the centre.

* `FurtherProofs.EmergentFermions.passing`: the restriction.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X X' : HalfBraided MD}
  {s : X.obj ⟶ X'.obj}

variable (X X' s) in
/-- **The objects that `s` passes.** Their marks are the cells over `s`, their 1-morphisms those
that commute with the cells. -/
def passing : Restriction MD where
  Mark y := CellAt X.braiding.app X'.braiding.app s y
  Mem γ δ f := CellsCommute X.braiding.squares X'.braiding.squares f γ δ
  id_mem := cellsCommute_id
  comp_mem := CellsCommute.comp
  tensorMark γ δ :=
    (exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ).choose
  tensor_mem hf hg := hf.tensor hg (exists_cellsPaste _ _ _ _).choose_spec
    (exists_cellsPaste _ _ _ _).choose_spec
  assoc_mem _ _ _ := cellsCommute_assoc (exists_cellsPaste _ _ _ _).choose_spec
    (exists_cellsPaste _ _ _ _).choose_spec (exists_cellsPaste _ _ _ _).choose_spec
    (exists_cellsPaste _ _ _ _).choose_spec
  assocInv_mem _ _ _ := CellsCommute.inv (e := appEquivalence MD.associator ((_, _), _))
    (cellsCommute_assoc (exists_cellsPaste _ _ _ _).choose_spec
      (exists_cellsPaste _ _ _ _).choose_spec (exists_cellsPaste _ _ _ _).choose_spec
      (exists_cellsPaste _ _ _ _).choose_spec)
  unitMark := (exists_unitCellAt X X' s).choose
  left_mem _ := (exists_unitCellAt X X' s).choose_spec.1 (exists_cellsPaste _ _ _ _).choose_spec
  leftInv_mem _ := CellsCommute.inv (e := appEquivalence MD.tensorUnit.leftUnitor _)
    ((exists_unitCellAt X X' s).choose_spec.1 (exists_cellsPaste _ _ _ _).choose_spec)
  right_mem _ := (exists_unitCellAt X X' s).choose_spec.2 (exists_cellsPaste _ _ _ _).choose_spec
  rightInv_mem _ := CellsCommute.inv (e := appEquivalence MD.tensorUnit.rightUnitor _)
    ((exists_unitCellAt X X' s).choose_spec.2 (exists_cellsPaste _ _ _ _).choose_spec)

end FurtherProofs.EmergentFermions

end
