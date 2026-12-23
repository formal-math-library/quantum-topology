/-
Points of the 3-sphere seen from a point of it.
-/
import Canon.Lemmas.FloerLinks.Ball.ProjectionImage
import Canon.Lemmas.Lasagna.Pole.Rotation

/-!
# Points of the sphere seen from a point

The 3-sphere is turned so that a given point becomes the pole, and then projected to space.  The
image depends smoothly on both points as long as they differ.

* `FloerLinks.Ball.seenFrom`: the point of space that is seen.
* `FloerLinks.Ball.contDiffAt_seenFrom`: it depends smoothly on both points.
-/

open scoped ContDiff
open Metric

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- A point of the sphere other than `v`, seen from `v`, has last coordinate other than one. -/
theorem mulConj_three_ne_one {v y : sphere (0 : E₄) 1} (h : y ≠ v) :
    Lasagna.Pole.mulConj (v : E₄) y 3 ≠ 1 := by
  intro e
  have hne : Lasagna.Pole.mulConj (v : E₄) y ≠ EuclideanSpace.single 3 1 := fun e' => h (by
    refine (Lasagna.Pole.sphereTurn_eq_pole_iff v y).1 (Subtype.ext ?_)
    rw [Lasagna.Pole.coe_sphereTurn, e']
    rfl)
  obtain ⟨x, hx⟩ := exists_stereoInv_eq
    (by rw [Lasagna.Pole.norm_mulConj, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul]) hne
  exact Knot.stereoInv_apply_three_ne_one x (by rw [hx]; exact e)

/-- The point of space that is seen from `v` at `y`. -/
def seenFrom (v y : E₄) : EuclideanSpace ℝ (Fin 3) := Knot.stereoProj (Lasagna.Pole.mulConj v y)

/-- The point seen depends smoothly on both points away from the centre of projection. -/
theorem contDiffAt_seenFrom {v y : E₄} (h : Lasagna.Pole.mulConj v y 3 ≠ 1) :
    ContDiffAt ℝ ∞ (fun p : E₄ × E₄ => seenFrom p.1 p.2) (v, y) :=
  (Knot.contDiffOn_stereoProj.contDiffAt
    ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds h)).comp (v, y)
      Lasagna.Pole.contDiff_mulConj.contDiffAt

end FloerLinks.Ball

end
