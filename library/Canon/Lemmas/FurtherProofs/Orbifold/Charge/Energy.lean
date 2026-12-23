/-
The density of the energy over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature

/-!
# The density of the energy over orbifolds

The density of the energy of a connection over an orbifold is continuous.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.continuous_energyDensity`: continuity.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The density of the energy as a sum over all pairs of vectors of the frame. -/
theorem two_mul_energyDensity (F : QuaternionBundle T) (A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (x : X) : 2 * F.energyDensity A x = ∑ i, ∑ j, ‖F.curvature A i j x‖ ^ 2 :=
  F.onCover.two_mul_energyDensity (A ∘ proj) (lift x)

/-- The density of the energy is continuous. -/
theorem continuous_energyDensity [I.Boundaryless] (hA : F.IsConnection A) :
    Continuous (F.energyDensity A) :=
  (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 <|
    (InstantonKnot.QuaternionBundle.continuous_energyDensity
      (isConnection_comp_proj_iff.2 hA)).congr fun y => energyDensity_proj (hA.1.isDiffAt (proj y))

end FurtherProofs.Orbifold.QuaternionBundle
