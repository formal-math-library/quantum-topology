/-
Uniqueness of geodesics of hyperbolic 3-space: points determined by their distances to two points
of a geodesic line, and midpoints.
-/
import Canon.Lemmas.Hyperbolic.BallGeometry
import Canon.Lemmas.Hyperbolic.GeodesicLine

/-!
# Uniqueness of geodesics and of midpoints in hyperbolic 3-space

* `Hyperbolic.UpperHalfSpace.eq_of_dist_eq_of_isometry`: a point that has the same distances to
  two distinct points of a geodesic line as a point of the line is that point.
* `Hyperbolic.UpperHalfSpace.eq_of_dist_le_half`: two distinct points of `H³` have at most one
  midpoint.
-/

namespace Hyperbolic

namespace UpperHalfSpace

open Matrix Geodesic

/-- A point is determined by its distances to two points of a geodesic line: if `γ` is an
isometric map of the real line into `H³` and the point `x` has the same distances to `γ s` and
`γ s'`, `s ≠ s'`, as the point `γ t` of the line, then `x = γ t`. -/
theorem eq_of_dist_eq_of_isometry {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) {s s' t : ℝ}
    (hs : s ≠ s') {x : UpperHalfSpace} (h1 : dist x (γ s) = dist (γ t) (γ s))
    (h2 : dist x (γ s') = dist (γ t) (γ s')) : x = γ t := by
  obtain ⟨g, hg⟩ := exists_range_eq_image_axis_of_isometry hγ
  have hz : ∀ u : ℝ, (g⁻¹ • γ u).z = 0 := by
    intro u
    have hu : γ u ∈ (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} := by
      rw [← hg]
      exact Set.mem_range_self u
    obtain ⟨a, ha, hga⟩ := hu
    rw [← hga]
    change (g⁻¹ • g • a).z = 0
    rw [inv_smul_smul]
    exact ha
  have hne : g⁻¹ • γ s ≠ g⁻¹ • γ s' := by
    intro h
    exact hs (hγ.injective (smul_left_cancel _ h))
  have key := eq_of_dist_eq_of_z_eq_zero (x := g⁻¹ • x) (hz s) (hz s') (hz t) hne
    (by rw [dist_smul, dist_smul, h1]) (by rw [dist_smul, dist_smul, h2])
  exact smul_left_cancel _ key

/-- Midpoints are unique: if the distances from `x` to `a` and to `b`, and also the distances
from `x'` to `a` and to `b`, are at most half the distance of the distinct points `a` and `b`,
then `x = x'`. -/
theorem eq_of_dist_le_half {a b x x' : UpperHalfSpace} (hab : a ≠ b)
    (h1 : dist a x ≤ dist a b / 2) (h2 : dist x b ≤ dist a b / 2)
    (h1' : dist a x' ≤ dist a b / 2) (h2' : dist x' b ≤ dist a b / 2) : x = x' := by
  obtain ⟨γ, hγ, h0, hd⟩ := exists_isometry_geodesic a b
  have hpos : 0 < dist a b := dist_pos.2 hab
  have key : ∀ y : UpperHalfSpace, dist a y ≤ dist a b / 2 → dist y b ≤ dist a b / 2 →
      y = γ (dist a b / 2) := by
    intro y hy1 hy2
    have htri := dist_triangle a y b
    have e1 : dist a y = dist a b / 2 := by linarith
    have e2 : dist y b = dist a b / 2 := by linarith
    have d1 : dist (γ (dist a b / 2)) (γ 0) = dist a b / 2 := by
      rw [hγ.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    have d2 : dist (γ (dist a b / 2)) (γ (dist a b)) = dist a b / 2 := by
      rw [hγ.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]
      ring
    refine eq_of_dist_eq_of_isometry hγ (s := 0) (s' := dist a b) hpos.ne ?_ ?_
    · rw [d1, h0, dist_comm, e1]
    · rw [d2, hd, e2]
  rw [key x h1 h2, key x' h1' h2']

end UpperHalfSpace

end Hyperbolic
