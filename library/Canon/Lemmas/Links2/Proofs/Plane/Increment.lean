/-
The increase of a logarithm along a closed curve: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Other.Proofs.Lemmas.Topology.PlaneWinding

/-!
# The increase of a logarithm along a closed curve

`Canon.CircleWinding.increment g` is the increase of a logarithm along a closed curve `g` in the
plane without zero, parametrised by the circle.  The official `Published2.Winding.logChange` is the
change of a logarithm along a path, parametrised by the unit interval.

## Main results

* `Published2.Links.Plane.increment_eq_logChange`: they agree for the path that runs once along the
  closed curve.
* `Published2.Links.Plane.increment_eq_windingNumber`: the increase is `2πi` times the official
  winding number about zero.
-/

open Set
open scoped Real unitInterval

namespace Published2.Links.Plane

/-- For a closed curve in the plane without zero, the increase of a logarithm in the sense of the
proofs is the official change of a logarithm along the path that runs once along the curve,
counterclockwise from the image of one. -/
theorem increment_eq_logChange (g : C(Circle, {z : ℂ // z ≠ 0})) :
    Canon.CircleWinding.increment g = Winding.logChange (g.comp Canon.circlePath) := by
  obtain ⟨l, hl⟩ := Winding.exists_log (g.comp Canon.circlePath)
  rw [Winding.logChange_eq_sub l.continuous hl, Canon.CircleWinding.increment]
  refine (Canon.logIncrement_eq _ _ (l.comp ⟨fun s => (⟨s.1 1, _⟩ : I), _⟩) (fun p => hl _)
    0 1).trans (congrArg₂ (· - ·) (congrArg l ?_) (congrArg l ?_)) <;>
  exact Subtype.ext (by simp [Canon.simplexVertex])

/-- The increase of a logarithm along a closed curve in the plane without zero is `2πi` times the
official winding number of the curve about zero. -/
theorem increment_eq_windingNumber (g : C(Circle, {z : ℂ // z ≠ 0})) :
    Canon.CircleWinding.increment g =
      Winding.windingNumber 0 (g.comp Canon.circlePath) * (2 * π * Complex.I) := by
  obtain ⟨n, hn⟩ := Canon.CircleWinding.exists_increment_eq g
  have h : Winding.windingNumber 0 (g.comp Canon.circlePath) =
      (Winding.logChange (g.comp Canon.circlePath)).im / (2 * π) := by
    simp only [Winding.windingNumber, sub_zero]
    rfl
  have him : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by
    simp [Complex.mul_im]
  rw [h, ← increment_eq_logChange, hn, him, mul_div_cancel_right₀ _ (by positivity)]
  simp

end Published2.Links.Plane
