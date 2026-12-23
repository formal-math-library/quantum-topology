/-
The core circle of the annulus as a framed link over it.
-/
import Canon.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.Annulus.CoreCurves

/-!
# The core circle in the annulus

## Main definitions

* `Homfly.Annulus.coreCircle`: the circle of radius `3 / 2` at height `0` with the vertical
  field, as a framed link over the annulus.

## Main results

* `Homfly.Annulus.norm_shadow_of_mem_coreCircle`: its points are at distance `3 / 2` from the axis.
-/

noncomputable section

namespace Homfly.Annulus

open Set
open scoped ContDiff
open Braid.ClosedBraid (cyl)

/-- Core points are at distance `3 / 2` from the axis. -/
theorem norm_shadow_core (θ : ℝ) : ‖shadow (cyl (3 / 2, 0) θ)‖ = 3 / 2 := by
  rw [norm_shadow, show cyl (3 / 2, 0) θ 0 ^ 2 + cyl (3 / 2, 0) θ 1 ^ 2 = (3 / 2) ^ 2 by
    simp [cyl]
    linear_combination (9 / 4 : ℝ) * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq (by norm_num)]

/-- The circle of radius `3 / 2` at height `0`, run counterclockwise, with the vertical field. -/
def coreCircle : ClosedLink region :=
  ⟨⟨0, 1, Fin.elim0, fun _ => (fun t => cyl (3 / 2, 0) (2 * Real.pi * t), fun _ => vertical)⟩,
    isSurfaceTangle_core⟩

/-- The points of the core circle are at distance `3 / 2` from the axis. -/
theorem norm_shadow_of_mem_coreCircle
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ coreCircle.1.points) : ‖shadow q.1‖ = 3 / 2 := by
  rcases hq with hq | hq <;> simp only [mem_iUnion] at hq <;> obtain ⟨i, t, -, a, e, b, -, -, rfl⟩ := hq
  · exact i.elim0
  · exact norm_shadow_core _

/-- The core circle has framed points. -/
theorem coreCircle_points_nonempty : coreCircle.1.points.Nonempty :=
  ⟨_, Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), 0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩)⟩

end Homfly.Annulus
