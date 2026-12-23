import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive

/-!
# The positive dagger of the matrix model

The conjugate transpose on the matrix model over `ℂ` is positive, so the complex Fibonacci
category is a C*-fusion category; its anyon `τ` is a simple object.
-/

open CategoryTheory TensorCat FusionMat

namespace FSymbol.Fibonacci

attribute [local instance] Fib.isFusion FusionMat.Obj.fintype

/-- The conjugate transpose of the matrix model is positive. -/
theorem isPositiveDagger_matrixModel (S : Type) : IsPositiveDagger (FusionMat.Obj ℂ S) :=
  FusionMat.isPositiveDagger

/-- The complex Fibonacci category is a C*-fusion category. -/
theorem Fib.isCStarFusion : IsCStarFusion (Fib complexDatum) :=
  have := Fib.isUnitaryFusion complexDatum conj_complexDatum_a conj_complexDatum_b
  FurtherNotions.isCStarFusion _

/-- The object `τ` of the complex Fibonacci category is simple. -/
theorem Fib.simple_tau : Simple (Fib.obj complexDatum 1) :=
  (Fib.realization complexDatum).simple (Fib.realization_generates complexDatum) 1

end FSymbol.Fibonacci
