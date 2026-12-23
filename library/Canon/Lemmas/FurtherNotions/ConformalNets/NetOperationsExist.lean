/-
Structure functors of nets that respect tensor products exist.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.NetsDicategory
import Canon.Lemmas.FurtherNotions.ConformalNets.TensorOperations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapStandard

/-!
# Structure functors of nets that respect tensor products exist

For all choices of vacuum sectors and fusions there are structure functors on nets, defects and
sectors, and their symmetric monoidal structures can be those of the spatial tensor products.

## Main results

* `FurtherNotions.ConformalNets.exists_hasNetOperations`: the structure functors exist.
-/

open FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FurtherNotions.ConformalNets

/-- **Structure functors of nets that respect tensor products exist**, for all choices of vacuum
sectors and fusions. -/
theorem exists_hasNetOperations (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ C : Dicategory.Operations smc.{1, 0}, HasNetTensorCells spatialTensor C.toCells ∧
      HasNetOperations O C ∧ HasTensorOperations spatialTensor O C := by
  obtain ⟨C, rfl, hl, hr⟩ := exists_choices O
  let L : LawfulChoices := ⟨C, hl, hr⟩
  exact ⟨L.transformations.toOperations, hasNetTensorCells,
    FurtherTheory.ConformalNets.hasNetOperations L,
    hasTensorOperations L C.isTensorStandard_middleSplitting⟩

end FurtherNotions.ConformalNets
