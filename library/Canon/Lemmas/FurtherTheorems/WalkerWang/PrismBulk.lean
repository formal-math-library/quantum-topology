/-
A short string in a triangular prism.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.Prism
import Canon.FurtherTheorems.WalkerWang

/-!
# A short string in a prism

The string `FurtherTheorems.WalkerWang.Prism.inOnly` runs in the bulk of a triangular prism. It is so
short that every face passes one of its ends.

## Main results

* `FurtherTheorems.WalkerWang.Prism.exists_bulkPath_inOnly`
* `FurtherTheorems.WalkerWang.Prism.source_mem_or_target_mem`
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang.Prism

/-- The string runs in the bulk. -/
theorem exists_bulkPath_inOnly :
    ∃ C : BulkPath faces curves (Fin.castAdd 3), C.toStringPath = inOnly :=
  ⟨{ inOnly with
    sourceCells := {p | inOnly.source ∈ faces.plaquetteVertices p}
    targetCells := {p | inOnly.target ∈ faces.plaquetteVertices p}
    threaded := {p | inOnly.source ∉ faces.plaquetteVertices p ∧
      inOnly.target ∉ faces.plaquetteVertices p ∧ ∃! w, StepsOver inOnly w ∧
        (w ∈ curves.loop (p.castAdd 3) ∨ curves.chord w ∈ curves.loop (p.castAdd 3))}
    isSubsystem := ⟨place, isSubsystem⟩
    isGuided := fun x hx p => by
      rw [← not_or, mem_loop]
      have h : ∀ x ∈ inOnly.start :: inOnly.inner, ∀ p : Fin 5, curveOf x ≠ p.castAdd 3 := by
        decide +kernel
      exact h x hx p
    mem_sourceCells := fun _ => Iff.rfl
    mem_targetCells := fun _ => Iff.rfl
    mem_threaded := fun _ => Iff.rfl }, rfl⟩

set_option synthInstance.maxSize 4000 in
/-- Every face passes one of its ends. -/
theorem source_mem_or_target_mem (p : Fin 5) :
    inOnly.source ∈ faces.plaquetteVertices p ∨ inOnly.target ∈ faces.plaquetteVertices p := by
  rw [mem_plaquetteVertices, mem_plaquetteVertices]
  decide +kernel +revert

/-- It leads from one vertex to another. -/
theorem inOnly_ends : inOnly.stop ≠ inOnly.start ∧ inOnly.source ≠ inOnly.target := by
  constructor <;> decide +kernel

end FurtherTheorems.WalkerWang.Prism
