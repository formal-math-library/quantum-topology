import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.BlackboardFrame
import Canon.Published3.Knot.BlackboardCoordinates

/-!
# The blackboard coordinates along a curve

`Canon.blackboardFrame` and `Published3.blackboardCoordinates` are the same coordinates near a curve
in space: the real axis goes along the blackboard framing and the imaginary axis upwards.

## Main results

* `Published3.Links.blackboardFrame_eq`: the two functions agree.
-/

namespace Published3.Links

/-- The blackboard coordinates of the two parts of the library agree along every curve. -/
theorem blackboardFrame_eq (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Canon.blackboardFrame γ = Function.curry (blackboardCoordinates γ) := by
  have h : !₂[0, 0, 1] = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext j
    fin_cases j <;> simp
  funext t ζ
  exact congrArg (fun v => γ t + ζ.re • blackboardField γ t + ζ.im • v) h

end Published3.Links
