/-
The two circles of the standard Heegaard diagram of genus one of the 3-sphere, in coordinates.
-/
import Canon.Lemmas.Manifold3.CliffordChart

/-!
# The circles of the genus one diagram of the 3-sphere lie on the sphere

The lower circle `u ↦ (u, -1) / √2` and the upper circle `u ↦ (-1, u) / √2` of the standard
Heegaard diagram of genus one, written in the four real coordinates, consist of unit vectors.

* `Kuperberg.cliffordLower_mem_sphere`, `Kuperberg.cliffordUpper_mem_sphere`: the points of the
  two circles lie on the unit sphere of `ℝ⁴`.
-/

open scoped Real
open Metric

namespace Kuperberg

/-- The point `(u, -1) / √2` of `ℝ⁴`, for a complex number `u` of absolute value `1`, lies on
the unit sphere. -/
theorem cliffordLower_mem_sphere (u : Circle) :
    (!₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h := Manifold3.norm_clifford_point u (Circle.exp π)
  rw [Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div] at h
  exact mem_sphere_zero_iff_norm.2 h

/-- The point `(-1, u) / √2` of `ℝ⁴`, for a complex number `u` of absolute value `1`, lies on
the unit sphere. -/
theorem cliffordUpper_mem_sphere (u : Circle) :
    (!₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] : EuclideanSpace ℝ (Fin 4)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h := Manifold3.norm_clifford_point (Circle.exp π) u
  rw [Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div] at h
  exact mem_sphere_zero_iff_norm.2 h

end Kuperberg
