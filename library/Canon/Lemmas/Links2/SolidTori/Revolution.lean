/-
Solid tori of revolution in three-space, parametrised by the standard solid torus.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm

/-!
# Solid tori of revolution

The solid torus of revolution at the height `s` of the space `ℂ × ℝ` consists of the points at
distance at most `1` from the circle of radius `2` about the axis at that height.  It is
parametrised by the standard solid torus `S¹ × D²`.  Two of them, at the heights `0` and `3`, serve
as an example of a family of disjoint solid tori.
-/

open Metric Topology

namespace Published2.SolidTori

/-- The parametrisation of the solid torus of revolution at the height `s` of the space `ℂ × ℝ`: the
point `z` of the circle turns about the axis, and `w` is the coordinate in the half-plane. -/
noncomputable def revolution (s : ℝ) (p : Circle × closedBall (0 : ℂ) 1) : ℂ × ℝ :=
  (((2 + (p.2 : ℂ).re : ℝ) : ℂ) * p.1, (p.2 : ℂ).im + s)

/-- Two solid tori of revolution, at the heights `0` and `3`. -/
noncomputable def revolutionPair (i : Bool) : Circle × closedBall (0 : ℂ) 1 → ℂ × ℝ :=
  revolution (if i then 3 else 0)

/-- For a point `w` of the closed unit disc, `2 + Re w` is positive. -/
theorem two_add_re_pos (w : closedBall (0 : ℂ) 1) : 0 < 2 + (w : ℂ).re := by
  have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
  have h2 := Complex.abs_re_le_norm (w : ℂ)
  have h3 := neg_abs_le (w : ℂ).re
  linarith

/-- The point with disc coordinate `w` has distance `2 + Re w` from the axis. -/
theorem norm_revolution_fst (s : ℝ) (p : Circle × closedBall (0 : ℂ) 1) :
    ‖(revolution s p).1‖ = 2 + (p.2 : ℂ).re := by
  show ‖((2 + (p.2 : ℂ).re : ℝ) : ℂ) * p.1‖ = _
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (two_add_re_pos p.2)]

/-- The heights in a solid torus of revolution differ by at most `1` from that of the circle. -/
theorem abs_revolution_snd_sub_le (s : ℝ) (p : Circle × closedBall (0 : ℂ) 1) :
    |(revolution s p).2 - s| ≤ 1 := by
  show |(p.2 : ℂ).im + s - s| ≤ 1
  rw [add_sub_cancel_right]
  exact (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp p.2.2)

/-- The parametrisation of the solid torus of revolution is an embedding. -/
theorem isEmbedding_revolution (s : ℝ) : IsEmbedding (revolution s) := by
  have hc : Continuous (revolution s) := by unfold revolution; fun_prop
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine (hc.isClosedEmbedding fun p q h => ?_).isEmbedding
  have h1 : (p.2 : ℂ).re = (q.2 : ℂ).re := by
    have := congrArg (fun y : ℂ × ℝ => ‖y.1‖) h
    simp only [norm_revolution_fst] at this
    linarith
  have h2 : (p.2 : ℂ).im = (q.2 : ℂ).im := by
    have : (p.2 : ℂ).im + s = (q.2 : ℂ).im + s := congrArg Prod.snd h
    linarith
  have h3 : ((2 + (p.2 : ℂ).re : ℝ) : ℂ) * p.1 = ((2 + (q.2 : ℂ).re : ℝ) : ℂ) * q.1 :=
    congrArg Prod.fst h
  rw [h1] at h3
  have h4 : ((2 + (q.2 : ℂ).re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (two_add_re_pos q.2).ne'
  exact Prod.ext (Circle.ext (mul_left_cancel₀ h4 h3)) (Subtype.ext (Complex.ext h1 h2))

end Published2.SolidTori
