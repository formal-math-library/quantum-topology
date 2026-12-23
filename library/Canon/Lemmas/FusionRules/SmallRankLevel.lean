/-
The fusion rules of small rank as those of `SU(2)` at a level, and as a product.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.FusionRules.SmallRank

/-!
# The fusion rules of small rank as those of `SU(2)` at a level

The tables of `(A₁, 3)`, `(A₁, 5)_{1/2}` and `(A₁, 7)_{1/2}` are the truncated Clebsch–Gordan rules
at the levels `3`, `5` and `7`, for all spins or for the integer ones.  The table of `Fib × Fib` is
the product of two tables of the Fibonacci rules.

## Main results

* `FusionRules.a13_eq_fusionCoeff`, `FusionRules.a15Half_eq_fusionCoeff`,
  `FusionRules.a17Half_eq_fusionCoeff`
* `FusionRules.fibFib_finProdFinEquiv`
-/

namespace FusionRules

/-- **The rules of `(A₁, 3)` are those of `SU(2)` at level `3`**, the label `i` being the highest
weight. -/
theorem a13_eq_fusionCoeff (i j l : Fin 4) : a13 i j l = AffineSl2.fusionCoeff 3 i j l := by
  revert i j l
  decide

/-- **The rules of `(A₁, 5)_{1/2}` are those of the integer spins of `SU(2)` at level `5`**: the
labels `1`, `α`, `β` have the highest weights `0`, `4`, `2`. -/
theorem a15Half_eq_fusionCoeff (i j l : Fin 3) :
    a15Half i j l = AffineSl2.fusionCoeff 5 (![0, 4, 2] i) (![0, 4, 2] j) (![0, 4, 2] l) := by
  revert i j l
  decide

/-- **The rules of `(A₁, 7)_{1/2}` are those of the integer spins of `SU(2)` at level `7`**: the
labels `1`, `α`, `ω`, `ρ` have the highest weights `0`, `6`, `2`, `4`. -/
theorem a17Half_eq_fusionCoeff (i j l : Fin 4) :
    a17Half i j l =
      AffineSl2.fusionCoeff 7 (![0, 6, 2, 4] i) (![0, 6, 2, 4] j) (![0, 6, 2, 4] l) := by
  revert i j l
  decide

/-- **The rules of `Fib × Fib` are the product of two copies of the Fibonacci rules**: the label
`a × b` has the number `a + 2 b`. -/
theorem fibFib_finProdFinEquiv (a b a' b' a'' b'' : Fin 2) :
    fibFib (finProdFinEquiv (b, a)) (finProdFinEquiv (b', a')) (finProdFinEquiv (b'', a'')) =
      fibonacci a a' a'' * fibonacci b b' b'' := by
  revert a b a' b' a'' b''
  decide

end FusionRules
