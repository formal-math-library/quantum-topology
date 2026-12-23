/-
The Fibonacci categories realise the Fibonacci fusion rules.
-/
import Canon.FusionRules.SmallRank
import Canon.Lemmas.FSymbol.FusionRules
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.TensorCat.HasFusionRules

universe v

namespace FSymbol.Fibonacci

open CategoryTheory MonoidalCategory

/-- The table of the Fibonacci fusion rules has the entry one on the admissible channels and
zero elsewhere. -/
theorem fibonacci_eq_fusion :
    FusionRules.fibonacci = fun s t u : Fin 2 => if fusion s t u then 1 else 0 := by
  funext s t u
  revert s t u
  decide

/-- The two simple objects of a Fibonacci category realise the Fibonacci fusion rules. -/
theorem Fib.hasFusionRules {k : Type v} [Field k] (d : Datum k) :
    TensorCat.RealisesFusionRules k FusionRules.fibonacci (Fib.obj d) := by
  rw [fibonacci_eq_fusion]
  exact (Fib.realization d).hasFusionRules (Iso.refl _) (Fib.realization_generates d)

/-- A Fibonacci category has finitely many isomorphism classes of simple objects: its two
simple objects represent them all. -/
instance Fib.finite_simpleClass {k : Type v} [Field k] (d : Datum k) :
    Finite (TensorCat.SimpleClass (Fib d)) :=
  Finite.of_equiv _ (Fib.hasFusionRules d).simpleClassEquiv

end FSymbol.Fibonacci
