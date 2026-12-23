import Canon.Lemmas.JonesDichotomy.VerifierCNF
import Mathlib

/-!
# The value of a clause

The construction of the formula of a counting verifier evaluates a clause, a list of literals
`(v, b)`, under values of the variables `v : ℕ`. This is the evaluation of clauses of Lean's
library for satisfiability, for clauses whose variables are the natural numbers.

## Main results

* `Published3.Links.clauseEval_eq`: the two evaluations are equal.
-/

namespace Published3.Links

/-- The value of a clause in the variables `ℕ` is its value `Std.Sat.CNF.Clause.eval`: it is true
when some literal `(v, b)` of the clause has `σ v = b`. -/
theorem clauseEval_eq (σ : ℕ → Bool) (c : List (ℕ × Bool)) :
    JonesDichotomy.clauseEval σ c = Std.Sat.CNF.Clause.eval σ c :=
  rfl

end Published3.Links
