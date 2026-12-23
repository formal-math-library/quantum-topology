/-
The symmetric monoidal 3-category of conformal nets, with all its cells.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.NetsDicategory
import Canon.Lemmas.FieldTheoryResults.Dicategory.Forget

/-!
# The symmetric monoidal 3-category of conformal nets

The 3-category of finite conformal nets, defects, sectors and intertwiners is made from standard
forms, fusions, vacuum sectors and a diffeomorphism that shifts the gap between two defects. Once
these are chosen, every cell of it is given: the operations, the symmetric monoidal structures,
which are the spatial tensor products, and all coherence cells, among them the passes, the swap,
the identity expansions and the flips.

## Main results

* `FieldTheoryResults.ConformalNets.LawfulChoices.hasNetTensorCells`,
  `FieldTheoryResults.ConformalNets.LawfulChoices.isNetsDicategory`,
  `FieldTheoryResults.ConformalNets.LawfulChoices.hasNetMorphisms`: its cells are nets, defects, sectors and
  intertwiners, with the operations and structures of the source.
-/

namespace FieldTheoryResults.ConformalNets.LawfulChoices

variable (C : LawfulChoices)

/-- Its symmetric monoidal categories of objects, 1-cells and 2-cells are those of finite nets, of
defects and of sectors with their spatial tensor products. -/
theorem hasNetTensorCells : HasNetTensorCells spatialTensor C.dicategory.toCells :=
  FieldTheoryResults.ConformalNets.hasNetTensorCells

/-- Its operations are fusion of defects, vacuum sectors, vertical and horizontal fusion of sectors
and identity sectors, and its unit and associativity cells are the canonical ones. -/
theorem isNetsDicategory : IsNetsDicategory C.op C.dicategory.toTransformations :=
  FurtherTheory.ConformalNets.isNetsDicategory C

/-- The cells of its tricategory are nets, defects, sectors and intertwiners, composed as maps. -/
theorem hasNetMorphisms : HasNetMorphisms C.dicategory.forget.toCells :=
  HasNetCells.hasNetMorphisms ⟨⟨rfl, rfl, rfl⟩, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end FieldTheoryResults.ConformalNets.LawfulChoices
