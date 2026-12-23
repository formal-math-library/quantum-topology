import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.PlanarAlgebra.RightTrace

/-!
# The value of the closure and the right trace

`PlanarAlgebraB.Presentation.closureValue` is a function of combinations of tangles, and the right
trace `PlanarAlgebraB.Presentation.rightTrace` is a function of the elements of a planar algebra
that they present.  The value of the closure of a combination of tangles is the right trace of the
element that it presents, and the right trace is the only function with this property.

## Main statements

* `Published.Links.ClosureValue.closureValue`: the value of the closure is a right trace.
* `Published.Links.ClosureValue.eq_rightTrace`: the right trace is determined by the values of the
  closures.
-/

universe u v w

open PlanarAlgebraB

namespace Published.Links.ClosureValue

variable {L : ℕ → Type u} {K : Type w} {P : ℕ → Type v} [Field K] [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **The trace of a combination of tangles.**  The value
`PlanarAlgebraB.Presentation.closureValue` of the closure of a combination `z` of tangles is the
right trace `PlanarAlgebraB.Presentation.rightTrace` of the element that `z` presents. -/
theorem closureValue (Φ : Presentation K L P incl) (n : ℕ)
    (z : MonoidAlgebra K (TangleB L false n n)) :
    Φ.closureValue n z = Φ.rightTrace n (Φ.toFun n z) := by
  rw [Φ.rightTrace_toFun, funext (TangleB.closureRight_eq_closure n)]
  rfl

/-- A function on the `n`-th level of the algebra whose value at the element that a combination of
tangles presents is the value of its closure is the right trace. -/
theorem eq_rightTrace (Φ : Presentation K L P incl) (n : ℕ) (t : P n → K)
    (ht : ∀ z, Φ.closureValue n z = t (Φ.toFun n z)) : t = Φ.rightTrace n :=
  funext fun x => by
    obtain ⟨z, rfl⟩ := Φ.surjective n x
    rw [← ht, closureValue]

end Published.Links.ClosureValue
