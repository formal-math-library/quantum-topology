/-
Closed polygons in the plane, their boundaries and winding numbers in the proofs and officially.
-/
import Canon.Lemmas.Port.Manifold.PlaneCurves.Triangle
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Winding
import Canon.Published2.Winding.Polygon

/-!
# Closed polygons in the plane

In the proofs a closed polygon with `n` vertices is a sequence `P` of points of the plane, indexed
by the integers, with `P n = P 0`.  The official polygons, those of Mathlib, are the families of `n`
points.  The boundaries agree, and the winding of the proofs is `2π` times the official winding
number.

## Main definitions and statements

* `Published2.Links.PlanePolygon.toPolygon`: the official polygon; every polygon is of this kind.
* `Published2.Links.PlanePolygon.boundary_eq`: the boundaries agree.
* `Published2.Links.PlanePolygon.winding_eq`, `Published2.Links.PlanePolygon.portWinding_eq`,
  `Published2.Links.PlanePolygon.triangleWinding_eq`: the windings agree.
-/

open Set Published2.Winding
open scoped Real

namespace Published2.Links.PlanePolygon

/-- The official polygon with the first `n` points of a sequence as its vertices. -/
def toPolygon (n : ℕ) (P : ℤ → ℂ) : Polygon ℂ n :=
  ⟨fun i => P i⟩

/-- Every official polygon comes from a sequence of points that is closed after `n` steps. -/
theorem exists_toPolygon_eq {n : ℕ} (p : Polygon ℂ n) :
    ∃ P : ℤ → ℂ, P n = P 0 ∧ toPolygon n P = p := by
  rcases n with _ | n
  · exact ⟨0, rfl, congrArg Polygon.mk (Subsingleton.elim _ _)⟩
  · exact ⟨fun i => p (Fin.ofNat (n + 1) i.toNat), by simp,
      congrArg Polygon.mk (funext fun i => congrArg p.vertices (by simp))⟩

variable {n : ℕ} {P : ℤ → ℂ}

/-- The next vertex of a closed polygon. -/
theorem toPolygon_finRotate (hP : P n = P 0) (i : Fin n) :
    toPolygon n P (finRotate n i) = P ((i : ℤ) + 1) := by
  obtain _ | n := n
  · exact i.elim0
  · show P ((finRotate (n + 1) i : ℕ) : ℤ) = _
    rw [coe_finRotate]
    split_ifs with h
    · rw [h]
      exact_mod_cast hP.symm
    · norm_cast

/-- For a closed polygon the union of the edges in the proofs is the official boundary. -/
theorem boundary_eq (hP : P n = P 0) :
    Canon.PlanePolygon.boundary n P = (toPolygon n P).boundary ℝ := by
  ext q
  simp only [Canon.PlanePolygon.mem_boundary, Canon.PlanePolygon.edge_eq_segment, Polygon.boundary,
    Polygon.edgeSet, affineSegment_eq_segment, mem_iUnion, toPolygon_finRotate hP]
  constructor
  · rintro ⟨i, ⟨h0, hn⟩, hq⟩
    lift i to ℕ using h0
    exact ⟨⟨i, by exact_mod_cast hn⟩, hq⟩
  · rintro ⟨i, hq⟩
    exact ⟨i, ⟨by positivity, by exact_mod_cast i.2⟩, hq⟩

/-- For a closed polygon and every point of the plane, on the polygon or not, the winding of the
proofs is `2π` times the official winding number. -/
theorem winding_eq (hP : P n = P 0) (q : ℂ) :
    Canon.PlanePolygon.winding n P q = 2 * π * polygonWindingNumber (toPolygon n P) q := by
  rw [polygonWindingNumber, mul_div_cancel₀ _ (by positivity), Canon.PlanePolygon.winding,
    Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [toPolygon_finRotate hP]; rfl

/-- The same for the second copy of the winding of the proofs. -/
theorem portWinding_eq (hP : P n = P 0) (q : ℂ) :
    Port.PlanePolygon.winding n P q = 2 * π * polygonWindingNumber (toPolygon n P) q :=
  winding_eq hP q

/-- The winding of the boundary of a triangle with the vertices `u`, `v`, `w` in the proofs, about
any point, is `2π` times the official winding number of the polygon with these three vertices. -/
theorem triangleWinding_eq (u v w q : ℂ) :
    Port.PlanePolygon.triangleWinding u v w q = 2 * π * polygonWindingNumber ⟨![u, v, w]⟩ q := by
  rw [polygonWindingNumber, mul_div_cancel₀ _ (by positivity), Fin.sum_univ_three]
  rfl

end Published2.Links.PlanePolygon
