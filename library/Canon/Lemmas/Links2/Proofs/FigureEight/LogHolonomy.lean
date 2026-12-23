/-
The holonomies of the figure eight knot complement along the surgery parameter.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.SurgeryShapes
import Canon.Topology.Knot.VolumeConjecture.FigureEightLogHolonomy

/-!
# The logarithmic holonomy of the figure eight knot

The proofs of the surgery theorem run through a family of solutions of the gluing equation of the
figure eight knot complement, with a complex parameter `v` in a slit strip.  Their function of `v`
for the holonomy of the meridian is the official log-holonomy parameter of the shapes with parameter
`v`, and the official parameter of the longitude is `2 v`.

## Main results

* `Published2.Links.FigureEight.logHolonomy_shape`
* `Published2.Links.FigureEight.surgeryMeridian_eq`
-/

open Complex Canon.UpperHalfSpace3.FigureEight.Surgery

namespace Published2.Links.FigureEight

/-- The shapes with parameter `v` solve the gluing equation. -/
theorem shape_gluing (v : ℂ) : shape v * shape (-v) * (shape v - 1) * (shape (-v) - 1) = 1 := by
  have h : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (shape (-v) * (shape (-v) - 1)) * shape_mul_sub_one v -
    exp v * shape_mul_sub_one (-v) + h

/-- For every parameter `v` in the strip, the official log-holonomy parameters of the two shapes
with parameter `v` are the function `meridian v` of the proofs and `2 v`. -/
theorem logHolonomy_shape {v : ℂ} (hv : v ∈ strip) :
    FigureEightKnot.logHolonomy (shape v) (shape (-v)) (shape_gluing v) = (meridian v, 2 * v) := by
  have hz := shape_im_pos hv
  have hw := shape_im_pos (neg_mem_strip hv)
  have hz0 : shape v ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz
  have hw0 : shape (-v) ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl _ hw
  have hz1 : (1 - shape v).im < 0 := by simpa using hz
  have hz10 : 1 - shape v ≠ 0 := fun h => by rw [h] at hz1; exact lt_irrefl _ hz1
  refine Prod.ext ?_ ?_
  · show log (shape (-v) * (1 - shape v)) = meridian v
    rw [meridian_eq hv, log_mul hw0 hz10]
    have h1 : 0 ≤ arg (shape (-v)) := arg_nonneg_iff.2 hw.le
    have h2 : arg (1 - shape v) < 0 := arg_neg_iff.2 hz1
    exact ⟨by linarith [neg_pi_lt_arg (1 - shape v)], by linarith [arg_le_pi (shape (-v))]⟩
  · show 2 * log (shape v * (1 - shape v)) = 2 * v
    rw [show shape v * (1 - shape v) = exp v by linear_combination -shape_mul_sub_one v,
      log_exp (abs_lt.1 hv.1).1 (abs_lt.1 hv.1).2.le]

/-- The logarithm of the holonomy of the meridian used in the proofs is the first official
log-holonomy parameter of the shapes, for every parameter in the strip. -/
theorem surgeryMeridian_eq {v : ℂ} (hv : v ∈ strip) :
    meridian v = (FigureEightKnot.logHolonomy (shape v) (shape (-v)) (shape_gluing v)).1 :=
  (congrArg Prod.fst (logHolonomy_shape hv)).symm

end Published2.Links.FigureEight
