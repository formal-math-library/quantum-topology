/-
The complement of a closed curve as an open subset.
-/
import Mathlib.Topology.Sets.Opens

/-!
# The complement of a curve

The lift of a bundle whose marking region is everything lives on the complement of the singular
set and the curve; here the singular set is empty.

## Main definitions

* `FurtherProofs.InstantonKnot.offCurve`
-/

open Set TopologicalSpace

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] {w : Set M}

/-- The complement of the curve, written as the set over which the lift of a marked bundle
lives. -/
def offCurve (hw : IsClosed w) : Opens M := ⟨univ \ (∅ ∪ w), by
  rw [empty_union, ← compl_eq_univ_sdiff]
  exact hw.isOpen_compl⟩

/-- The points off the curve. -/
@[simp]
theorem mem_offCurve (hw : IsClosed w) {x : M} : x ∈ offCurve hw ↔ x ∉ w := by
  change x ∈ univ \ (∅ ∪ w) ↔ x ∉ w
  simp

end FurtherProofs.InstantonKnot
