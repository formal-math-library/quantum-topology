import Canon.Sutured.Basic

/-!
# Points of the collars of a sutured manifold

The collars of the annuli are disjoint and injective, so that a point of a collar has one height.

## Main results

* `Published2.SuturedManifold.collar_mem_iUnion_iff`: a point of a collar lies in the union of the
  parts of all collars with heights in `J` exactly when its own height is in `J`.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : Sutured.SuturedManifold o)

/-- A point of a collar lies in the union of the parts of all collars with heights in `J` exactly
when its own height is in `J`. -/
theorem collar_mem_iUnion_iff (i : Fin γ.numAnnuli) (p : Circle × ℝ) (J : Set ℝ) :
    γ.collar i p ∈ (⋃ j, γ.collar j '' {q | q.2 ∈ J}) ↔ p.2 ∈ J := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, h, rfl⟩⟩
  obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hne
    exact (γ.collar_disjoint hne).le_bot ⟨⟨q, e⟩, ⟨p, rfl⟩⟩
  rwa [← (γ.collar_isEmbedding j).injective e]

/-- A point of a collar lies in `R₊` or in the parts of the collars with heights in `J` exactly when
its height is at least one or in `J`. -/
theorem collar_mem_rPlus_union_iff (i : Fin γ.numAnnuli) (p : Circle × ℝ) (J : Set ℝ) :
    γ.collar i p ∈ (γ.rPlus ∪ ⋃ j, γ.collar j '' {q | q.2 ∈ J}) ↔ 1 ≤ p.2 ∨ p.2 ∈ J := by
  rw [mem_union, γ.mem_rPlus_iff, collar_mem_iUnion_iff]

/-- A point of a collar lies in `R₋` or in the parts of the collars with heights in `J` exactly when
its height is at most minus one or in `J`. -/
theorem collar_mem_rMinus_union_iff (i : Fin γ.numAnnuli) (p : Circle × ℝ) (J : Set ℝ) :
    γ.collar i p ∈ (γ.rMinus ∪ ⋃ j, γ.collar j '' {q | q.2 ∈ J}) ↔ p.2 ≤ -1 ∨ p.2 ∈ J := by
  rw [mem_union, γ.mem_rMinus_iff, collar_mem_iUnion_iff]

end Published2.SuturedManifold
