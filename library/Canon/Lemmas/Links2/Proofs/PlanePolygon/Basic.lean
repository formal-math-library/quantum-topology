import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Winding
import Mathlib.Geometry.Polygon.Basic

/-!
# Closed plane polygons as periodic sequences

The proofs on plane polygons describe a closed polygon with `n` vertices by a sequence `P` of points
indexed by the integers, of period `n`. Mathlib's polygon with the same vertices is
`Published2.Links.PlanePolygon.polygon n P`.

## Main statements

* `Published2.Links.PlanePolygon.boundary_polygon`: both have the same boundary.
-/

open Set

noncomputable section

namespace Published2.Links.PlanePolygon

/-- The closed polygon with the vertices `P 0, …, P (n - 1)`. -/
def polygon (n : ℕ) (P : ℤ → ℂ) : Polygon ℂ n := ⟨fun i => P i⟩

variable {n : ℕ} {P : ℤ → ℂ}

/-- The vertex after the one with number `i`. -/
theorem polygon_finRotate (hP : P n = P 0) (i : Fin n) :
    polygon n P (finRotate n i) = P (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  rcases eq_or_ne i (Fin.last m) with rfl | hi
  · rw [finRotate_last]
    simpa [polygon] using hP.symm
  · have := finRotate_of_lt (Fin.val_lt_last hi)
    show P _ = _
    rw [this]
    simp

/-- The vertex before the one with number `i`. -/
theorem polygon_finRotate_symm (hP : ∀ i, P (i + n) = P i) (i : Fin n) :
    polygon n P ((finRotate n).symm i) = P (i - 1) := by
  obtain ⟨j, rfl⟩ := (finRotate n).surjective i
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.2; omega⟩
  rw [Equiv.symm_apply_apply]
  rcases eq_or_ne j (Fin.last m) with rfl | hi
  · rw [finRotate_last]
    have := hP (-1)
    simpa [polygon] using this
  · have := finRotate_of_lt (Fin.val_lt_last hi)
    rw [this]
    simp [polygon]

/-- **The boundary of a plane polygon.** If the sequence closes up after `n` steps, the union of its
first `n` edges is the boundary of Mathlib's polygon with the first `n` vertices. -/
theorem boundary_polygon (hP : P n = P 0) :
    (polygon n P).boundary ℝ = Canon.PlanePolygon.boundary n P := by
  ext q
  rw [Canon.PlanePolygon.mem_boundary, Polygon.boundary, mem_iUnion]
  have key : ∀ i : Fin n, (polygon n P).edgeSet ℝ i = Canon.PlanePolygon.edge P i := fun i => by
    rw [Canon.PlanePolygon.edge_eq_segment, Polygon.edgeSet, affineSegment_eq_segment,
      polygon_finRotate hP]
    rfl
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ⟨by positivity, by exact_mod_cast i.2⟩, key i ▸ hi⟩
  · rintro ⟨i, ⟨h0, h1⟩, hi⟩
    lift i to ℕ using h0
    exact ⟨⟨i, by exact_mod_cast h1⟩, (key ⟨i, by exact_mod_cast h1⟩).symm.subset hi⟩

end Published2.Links.PlanePolygon
