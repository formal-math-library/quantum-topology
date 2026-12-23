import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.KanInvertible

/-!
# Maps out of Kan complexes land in cores

Every edge of a Kan complex is invertible, so maps out of Kan complexes land in cores.

## Main results

* `InfinityCat.range_le_core_of_kanComplex`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- A map out of a Kan complex lands in the core of its target. -/
theorem range_le_core_of_kanComplex [KanComplex X] {Y : SSet.{u}} (φ : X ⟶ Y) :
    Subcomplex.range φ ≤ core Y := by
  rintro d _ ⟨x, rfl⟩ e
  exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply φ e.op x)
    ((isInvertibleEdge_of_kanComplex (Edge.mk' (X.map e.op x))).map φ)

end InfinityCat
