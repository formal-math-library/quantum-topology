/-
The class of the first cohomology given by a map to the circle.
-/
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Topology.ThreeManifold.NonSemisimple.Invariant

/-!
# The class of a map to the circle

The turns along a map to the circle, on loops, are a real class of the first cohomology.

## Main definitions

* `Circle.displacementClass ℓ`: the class of the values of `Circle.displacement ℓ` on loops.
-/

noncomputable section

namespace Circle

variable {X : Type*} [TopologicalSpace X] (ℓ : C(X, Circle))

/-- The class of the first cohomology given by the displacements of loops along `ℓ`. -/
def displacementClass : FirstCohomologyClass X ℝ where
  toFun := displacement ℓ
  homotopic := displacement_homotopic ℓ
  trans := displacement_trans ℓ
  conj p γ := by rw [displacement_trans, displacement_trans, displacement_symm]; ring

end Circle
