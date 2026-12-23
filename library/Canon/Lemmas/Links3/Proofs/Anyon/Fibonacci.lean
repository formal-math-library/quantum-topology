import Canon.FusionRules.SmallRank
import Canon.Lemmas.Anyon.Fibonacci
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Fibonacci fusion rules

The proofs about Fibonacci anyons give the fusion rules `τ × τ = 1 + τ` as a relation `Anyon.fibN`
on the labels `false` (the vacuum) and `true` (the particle `τ`). It is the official table
`FusionRules.fibonacci`, whose labels are `0` and `1`.
-/

namespace Published3.Links.Fibonacci

/-- **The Fibonacci rules agree.** The official multiplicity of `l` in the product of `i` and `j` is
`1` if the labels satisfy the relation `Anyon.fibN`, and `0` otherwise. -/
theorem fibonacci_eq (i j l : Fin 2) : FusionRules.fibonacci i j l =
    if Anyon.fibN (finTwoEquiv i) (finTwoEquiv j) (finTwoEquiv l) then 1 else 0 := by
  revert i j l
  decide

end Published3.Links.Fibonacci
