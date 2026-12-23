import Canon.Lemmas.FloerAnalysis.NICE.CellsDarts
import Canon.Published3.HeegaardDiagram.TwoChain

/-!
# The regions of two families of curves

The proofs take the region of a point of a surface on which a pair of families of curves is drawn.
The official notion is the type of all the regions.  The region of a point off the curves is the
official region that contains it (`Published2.Links.RegionOf.coe_eq_regionOf_iff`), so every
official region is one of these (`Published2.Links.RegionOf.exists_coe_eq_regionOf`), and for a
point on the curves the proofs have the empty set
(`Published2.Links.RegionOf.regionOf_eq_empty_iff`).
-/

open Set FloerAnalysis.Cells

namespace Published2.Links.RegionOf

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (P : CurvePair S d)

/-- The official regions of a pair of families. -/
abbrev Region : Type _ :=
  Published3.HeegaardDiagram.Region (fun i => range (P.curve false i)) fun i =>
    range (P.curve true i)

/-- **Regions.**  The region of a point for a pair of families is the official region that contains
the point. -/
theorem coe_eq_regionOf_iff (R : Region P) (q : S) :
    (R : Set S) = P.regionOf q ↔ q ∈ (R : Set S) := by
  obtain ⟨_, p, hp, rfl⟩ := R
  constructor
  · intro h
    have hne : (P.regionOf q).Nonempty := ⟨p, h ▸ mem_connectedComponentIn hp⟩
    exact h ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
  · exact fun h => connectedComponentIn_eq h

/-- Every official region is the region of a point off the curves. -/
theorem exists_coe_eq_regionOf (R : Region P) : ∃ q ∈ P.off, (R : Set S) = P.regionOf q := by
  obtain ⟨_, p, hp, rfl⟩ := R
  exact ⟨p, hp, rfl⟩

/-- The region of a point is empty exactly for the points on the curves. -/
theorem regionOf_eq_empty_iff (q : S) : P.regionOf q = ∅ ↔ q ∉ P.off := by
  rw [← not_nonempty_iff_eq_empty]
  exact not_congr connectedComponentIn_nonempty_iff

end Published2.Links.RegionOf
