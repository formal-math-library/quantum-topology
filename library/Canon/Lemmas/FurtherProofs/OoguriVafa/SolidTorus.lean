/-
Cylinder coordinates of the thickened annulus.
-/
import Canon.Braid.Closure
import Canon.Lemmas.Homfly.AnnulusStack

/-!
# The thickened annulus in cylinder coordinates

The Lagrangian of a knot is a solid torus, which is given by the angle about an axis, the height and
the distance from the axis.

* `FurtherProofs.OoguriVafa.cyl_mem_thickening_region`: the points whose distance from the axis is
  between `1` and `2` make up the thickened annulus.
-/

noncomputable section

namespace FurtherProofs.OoguriVafa

open Homfly

/-- The point with the cylinder coordinates `x` and the angle `t` has the distance `|x.1|` from the
axis. -/
theorem norm_shadow_cyl (x : ℝ × ℝ) (t : ℝ) : ‖shadow (Braid.ClosedBraid.cyl x t)‖ = |x.1| := by
  rw [Annulus.norm_shadow, ← Real.sqrt_sq_eq_abs]
  simp only [Braid.ClosedBraid.cyl, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- The points at a distance between `1` and `2` from the axis lie in the thickened annulus. -/
theorem cyl_mem_thickening_region {x : ℝ × ℝ} (h₁ : 1 < x.1) (h₂ : x.1 < 2) (t : ℝ) :
    Braid.ClosedBraid.cyl x t ∈ thickening Annulus.region := by
  rw [Annulus.mem_thickening_region, norm_shadow_cyl, abs_of_pos (one_pos.trans h₁)]
  exact ⟨h₁, h₂⟩

end FurtherProofs.OoguriVafa

end
