import Canon.Cluster.Scattering.Wall
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# Rational lines in the plane

## Main statements

* `Cluster.setOf_intPairing_plane_eq`: a point other than the origin lies on at most one rational
  line.
* `Cluster.intPairing_plane_ne_zero`: a point with a non-zero integer and an irrational coordinate
  lies on none.
-/

namespace Cluster

open Matrix

/-- The value of a covector of the plane. -/
theorem intPairing_plane (c : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    intPairing c x = c 0 * x 0 + c 1 * x 1 := by
  simp [intPairing, dotProduct]

/-- Two non-zero covectors of the plane that vanish at the same point, which is not the origin, have
the same line. -/
theorem setOf_intPairing_plane_eq {x : Fin 2 → ℝ} (hx : x ≠ 0) {c c' : Fin 2 → ℤ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) (h : intPairing c x = 0) (h' : intPairing c' x = 0) :
    {y : Fin 2 → ℝ | intPairing c y = 0} = {y : Fin 2 → ℝ | intPairing c' y = 0} := by
  rw [intPairing_plane] at h h'
  have key : (c 0 : ℝ) * c' 1 - c 1 * c' 0 = 0 := by
    by_contra hd
    refine hx (funext fun i => ?_)
    fin_cases i
    · refine (mul_eq_zero.1 (?_ : ((c 0 : ℝ) * c' 1 - c 1 * c' 0) * x 0 = 0)).resolve_left hd
      linear_combination (c' 1 : ℝ) * h - (c 1 : ℝ) * h'
    · refine (mul_eq_zero.1 (?_ : ((c 0 : ℝ) * c' 1 - c 1 * c' 0) * x 1 = 0)).resolve_left hd
      linear_combination (c 0 : ℝ) * h' - (c' 0 : ℝ) * h
  have hsub : ∀ {c c' : Fin 2 → ℤ}, c ≠ 0 → (c 0 : ℝ) * c' 1 - c 1 * c' 0 = 0 → ∀ y : Fin 2 → ℝ,
      intPairing c y = 0 → intPairing c' y = 0 := by
    intro c c' hc key y hy
    rw [intPairing_plane] at hy ⊢
    rcases eq_or_ne (c 0) 0 with h0 | h0
    · have h1 : (c 1 : ℝ) ≠ 0 := fun h1 => hc (funext fun i => by
        fin_cases i
        exacts [h0, by exact_mod_cast h1])
      refine (mul_eq_zero.1 (?_ : (c 1 : ℝ) * (c' 0 * y 0 + c' 1 * y 1) = 0)).resolve_left h1
      linear_combination (c' 1 : ℝ) * hy - y 0 * key
    · have h1 : (c 0 : ℝ) ≠ 0 := by exact_mod_cast h0
      refine (mul_eq_zero.1 (?_ : (c 0 : ℝ) * (c' 0 * y 0 + c' 1 * y 1) = 0)).resolve_left h1
      linear_combination (c' 0 : ℝ) * hy + y 1 * key
  exact Set.ext fun y => ⟨hsub hc key y, hsub hc' (by linarith) y⟩

/-- A point of the plane whose coordinates are a non-zero integer and an irrational number lies on
no rational line. -/
theorem intPairing_plane_ne_zero {c : Fin 2 → ℤ} (hc : c ≠ 0) {a : ℤ} (ha : a ≠ 0) {x : ℝ}
    (hx : Irrational x) : intPairing c ![(a : ℝ), x] ≠ 0 := by
  intro h
  have h' : (c 0 * a + c 1 * x : ℝ) = 0 := by simpa [intPairing_plane] using h
  have h1 : c 1 = 0 := by
    by_contra h1
    refine ((hx.intCast_mul h1).intCast_add (c 0 * a)).ne_zero ?_
    push_cast
    exact h'
  rw [h1, Int.cast_zero, zero_mul, add_zero] at h'
  have h0 : c 0 = 0 := by exact_mod_cast (mul_eq_zero.mp h').resolve_right (by exact_mod_cast ha)
  refine hc (funext fun i => ?_)
  fin_cases i
  exacts [h0, h1]

end Cluster
