/-
The R-symbols of the Fibonacci anyons.
-/
import Canon.Lemmas.Anyon.Fibonacci
import Canon.Published2.AnyonModel.Fibonacci

/-!
# The R-symbols of the Fibonacci anyons

The R-symbols of the Fibonacci anyons in the proofs are the official ones.

## Main results

* `Published2.Links.FibonacciR.fibR_eq`
-/

namespace Published2.Links.FibonacciR

/-- **The R-symbols.**  The R-symbols of the Fibonacci anyons in the proofs are the official ones,
for all labels, admissible or not. -/
theorem fibR_eq : Anyon.fibR = Published2.AnyonModel.fibonacciR := by
  funext a b c
  cases a <;> cases b <;> cases c <;>
    simp [Anyon.fibR, Anyon.fibN, Published2.AnyonModel.fibonacciR,
      YangLee.StringNet.vertexAllowed, neg_div]

end Published2.Links.FibonacciR
