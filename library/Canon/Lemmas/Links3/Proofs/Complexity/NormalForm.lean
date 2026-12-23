import Canon.Lemmas.JonesDichotomy.CodeOps
import Canon.Published3.Complexity.SatCount

/-!
# Formulas in conjunctive normal form

The proof of the dichotomy for the Jones polynomial uses formulas in conjunctive normal form whose
variables are natural numbers, written as lists of clauses. They are the formulas `Std.Sat.CNF ℕ` of
Lean's library, which are arrays of clauses.
-/

namespace Published3.Links

/-- The clauses of a formula are clauses of Lean's library in the variables `ℕ`. -/
theorem cnf_eq : JonesDichotomy.CNF = List (Std.Sat.CNF.Clause ℕ) :=
  rfl

end Published3.Links
