/-
The sign of the winding number of a loop in the circle and the official degree modulo two.
-/
import Canon.Lemmas.Links2.CircleMapDegree
import Canon.Lemmas.Links2.Proofs.Winding.LogShift
import Canon.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Lemmas.Topology.LoopSign
import Canon.Published2.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The parity of the winding of a loop in the circle

`Canon.loopSign g` is defined for functions `g` on the line with values in the circle.  The loops of
period one among them are the functions `t ↦ f (exp (2πit))` for the continuous maps `f` of the
circle to itself, and the sign of such a loop is the official degree modulo two of `f`.

## Main results

* `Published2.Links.Winding.loopSign_eq_sign`: the sign of a loop.
* `Published2.Links.Winding.loopSign_eq_one_iff`: the sign of an arbitrary function.
-/

open scoped Real

namespace Published2.Links.Winding

open Published2.CircleDegree

/-- The sign of the winding number of the loop `t ↦ f (exp (2πit))` is the official degree modulo
two of the map `f`. -/
theorem loopSign_eq_sign (f : C(Circle, Circle)) :
    Canon.loopSign (fun t => f (Circle.exp (2 * π * t))) = sign f := by
  obtain ⟨F, hF⟩ := Circle.exists_lift f
  rw [sign, mapDegree_eq_degree]
  exact Canon.loopSign_eq_negOnePow <| Canon.hasLogShift_of_angle (θ := fun t => F (2 * π * t))
    (by fun_prop) (fun t => hF _) fun t => by
      rw [mul_add, mul_one, Circle.lift_add_two_pi F.continuous hF]

/-- The sign of a function `g` on the line with values in the circle is `1` exactly when `g` is the
loop `t ↦ f (exp (2πit))` of a continuous map `f` of the circle whose official degree modulo two is
`1`.  It is `-1` for all other functions, loops or not. -/
theorem loopSign_eq_one_iff {g : ℝ → Circle} :
    Canon.loopSign g = 1 ↔
      ∃ f : C(Circle, Circle), (∀ t, f (Circle.exp (2 * π * t)) = g t) ∧ sign f = 1 := by
  constructor
  · intro h
    have h' : ∃ k : ℤ, Even k ∧ Canon.HasLogShift (fun t => (g t : ℂ)) k := by
      by_contra hn
      rw [Canon.loopSign, if_neg hn] at h
      exact absurd h (by decide)
    obtain ⟨k, -, hk⟩ := h'
    obtain ⟨hc, hp, -⟩ := hasLogShift_iff.1 hk
    have hp' : Function.Periodic g 1 := fun t => Circle.ext (hp t)
    have hc' : Continuous hp'.lift :=
      (Topology.IsInducing.subtypeVal.continuous_iff.2 hc).quotient_lift _
    let e := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
    have he : ∀ t : ℝ, e.symm (Circle.exp (2 * π * t)) = t := fun t => by
      rw [e.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    have hf : ∀ t, (⟨_, hc'.comp e.symm.continuous⟩ : C(Circle, Circle))
        (Circle.exp (2 * π * t)) = g t := fun t => by
      simp [he]
    exact ⟨_, hf, by rw [← loopSign_eq_sign, funext hf, h]⟩
  · rintro ⟨f, hf, h⟩
    rw [← funext hf, loopSign_eq_sign, h]

end Published2.Links.Winding
