import Canon.Lemmas.StatementNotions.KhovanovFlow.Permutohedron

/-!
# Permutohedra

In the proofs on the Khovanov homotopy type a point `p` of `ℝ^ι` is permutohedral on a finite set
`S` if its coordinates in `S` are those of a point of the permutohedron on `S`; the other
coordinates are arbitrary. The official permutohedron consists of the points of this kind whose
other coordinates are zero.

## Main statement

* `Published2.Links.KhovanovFlow.isPermutohedral_iff`
-/

open Finset StatementNotions StatementNotions.KhovanovFlow

namespace Published2.Links.KhovanovFlow

/-- A point is permutohedral on `S` in the sense of the proofs exactly when it lies in the official
permutohedron on `S` after its coordinates outside `S` are set to zero. -/
theorem isPermutohedral_iff {ι : Type*} (p : ι → ℝ) (S : Finset ι) :
    IsPermutohedral p S ↔ (S : Set ι).indicator p ∈ permutohedron S := by
  have h : ∀ i ∈ S, p i = (S : Set ι).indicator p i := fun i hi =>
    (Set.indicator_of_mem (mem_coe.2 hi) p).symm
  rw [mem_permutohedron_iff]
  exact ⟨fun hp => ⟨fun i hi => Set.indicator_of_notMem (mt mem_coe.1 hi) p, hp.congr h⟩,
    fun hp => hp.2.congr fun i hi => (h i hi).symm⟩

end Published2.Links.KhovanovFlow
