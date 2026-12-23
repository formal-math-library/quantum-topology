/-
The sum principle at a smooth sphere.
-/
import Canon.Lemmas.Knot.SphereParametrisation
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlong
import Canon.Lemmas.Knot.SumPrinciple.SumCircle
import Canon.Lemmas.Knot.SumPrinciple.TransportReparam

/-!
# The sum principle at a smooth sphere

A presented sphere of `ℝ³`, and hence every smooth sphere, has the sum principle for framed
charts (`Knot.IsPresentedSphere.hasFramedSumPrinciple`,
`Knot.IsSmoothSphere.hasFramedSumPrinciple`): closures of a knot along its framed charts at the
sphere exist, and their isotopy classes are the two summands of a decomposition of the knot that
does not depend on the chart.
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- A presented sphere has the sum principle for framed charts. -/
theorem IsPresentedSphere.hasFramedSumPrinciple (hS : IsPresentedSphere S) :
    HasFramedSumPrinciple S :=
  ⟨fun j _ hτ => exists_closures_of_isFramedChart hS j hτ,
    fun j _ h₀ => exists_isConnectedSum_forall_closure_of_isFramedChart hS j h₀⟩

/-- A smooth sphere has the sum principle for framed charts. -/
theorem IsSmoothSphere.hasFramedSumPrinciple (hS : IsSmoothSphere S) : HasFramedSumPrinciple S :=
  hS.isPresentedSphere.hasFramedSumPrinciple

end Knot
