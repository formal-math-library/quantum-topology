/-
A clasper without disk-leaves misses the link for which it is a clasper.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.SurgeryTube

/-!
# Claspers without disk-leaves

Only the disk-leaves of a clasper for a link may meet the link.  So a clasper without disk-leaves
lies in the complement of the link, together with the neighbourhoods that its charts cover.

## Main results

* `FurtherTheory.NullMove.disjoint_of_isSurgeryTube`: the neighbourhoods.
* `FurtherTheory.NullMove.disjoint_carrier`: the surface.
-/

open scoped Manifold ContDiff
open Set Clasper

namespace FurtherTheory.NullMove

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {C : GraphClasper o γ}

/-- The neighbourhoods of a clasper without disk-leaves miss the link. -/
theorem disjoint_of_isSurgeryTube (h : C.numDiskLeaves = 0) {U : Set M}
    {κ : Fin C.numEdges × Bool → ℝ × ℂ → M} (hU : C.IsSurgeryTube U κ) : Disjoint U γ := by
  refine disjoint_left.2 fun y hy hyγ => ?_
  obtain ⟨ends, twist, χ, hA, rfl, -⟩ := hU
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
  rcases c with l | d | v
  · exact hA.2.2.2.2.2.2.2.1 l p hp hyγ
  · exact (Fin.cast h d).elim0
  · exact hA.2.2.2.2.2.2.2.2.1 v p hp hyγ

/-- A clasper without disk-leaves misses the link. -/
theorem disjoint_carrier [T2Space M] (h : C.numDiskLeaves = 0) : Disjoint C.carrier γ := by
  obtain ⟨U, κ, hU, -⟩ := C.exists_isSurgeryTube_tube
  exact (disjoint_of_isSurgeryTube h hU).mono_left hU.carrier_subset_tube

end FurtherTheory.NullMove
