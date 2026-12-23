/-
Transverse crossings of a curve and a surface of Euclidean three-space.
-/
import Canon.Lemmas.Knot.SumPrinciple.BoxChart

/-!
# Transverse crossings of a curve and a surface

A curve `j` of `ℝ³` *crosses* a set `S` at the parameter `t₀` (`Knot.CrossesAt S j t₀`) when the
point `j t₀` lies on `S`, the set is a smooth surface near the point, flattened there by a box
chart (`Knot.IsBoxChart`), and the velocity of the curve is not tangent to the surface.  This is
the local condition under which a sphere cuts a knot into two arcs
(`Knot.SplitsAlong`): it only depends on the germ of the set at the point and on the velocity of
the curve.

## Main definitions

* `Knot.CrossesAt S j t₀`: the curve `j` crosses the set `S` at the parameter `t₀`.

## Main statements

* `Knot.CrossesAt.mem`: the crossing point lies on the set.
-/

open scoped ContDiff

namespace Knot

/-- The curve `j` *crosses* the set `S` at the parameter `t₀`: some box chart `κ` of `S`, a
smooth injective map of `ℝ³` into itself with positive Jacobian determinant that sends exactly
the points of the plane `x₀ = 0` into `S`, sends a point `c` of that plane to `j t₀`, and the
velocity of `j` at `t₀` is the image under the differential of `κ` at `c` of a vector `v` that
does not lie in the plane. -/
def CrossesAt (S : Set (EuclideanSpace ℝ (Fin 3))) (j : ℝ → EuclideanSpace ℝ (Fin 3))
    (t₀ : ℝ) : Prop :=
  ∃ (κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (c v : EuclideanSpace ℝ (Fin 3)),
    IsBoxChart S Set.univ κ ∧ c 0 = 0 ∧ κ c = j t₀ ∧ fderiv ℝ κ c v = deriv j t₀ ∧ v 0 ≠ 0

/-- A curve meets a set at the parameters at which it crosses the set. -/
theorem CrossesAt.mem {S : Set (EuclideanSpace ℝ (Fin 3))} {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t₀ : ℝ} (h : CrossesAt S j t₀) : j t₀ ∈ S := by
  obtain ⟨κ, c, v, hκ, hc, hκc, -⟩ := h
  rw [← hκc]
  exact (hκ.mem_iff c).2 hc

end Knot
