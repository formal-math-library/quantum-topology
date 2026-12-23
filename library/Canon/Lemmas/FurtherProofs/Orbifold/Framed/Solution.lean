/-
Solutions of the equation of anti-self-duality over an orbifold, their energy and their charge.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Solutions, energy and charge over orbifolds

The charge of a connection over an orbifold is counted so that the least bubbles at points with a
group of order two have charge one.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.charge`: the charge.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSolution`: the connections with `F⁺ + P A = 0`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {A : X → FormSpace}
  {P : (X → FormSpace) → X → FormSpace}

variable (F) in
/-- The connection `A` solves the equation `F⁺ + P A = 0`. -/
structure IsSolution (P : (X → FormSpace) → X → FormSpace) (A : X → FormSpace) : Prop where
  isConnection : F.IsConnection A
  selfDualCurvature_add (i : Fin 3) (x : X) : F.selfDualCurvature A i x + P A x i.succ = 0

/-- The density of the energy of a solution. -/
theorem IsSolution.energyDensity_eq (hA : F.IsSolution P A) (x : X) :
    F.energyDensity A x = ∑ i : Fin 3, ‖P A x i.succ‖ ^ 2 + 2 * F.chargeDensity A x := by
  rw [F.energyDensity_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), norm_neg]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

variable (F) in
/-- The charge of a connection: twice the second Chern number of the bundle, relative to the ends.
It is positive for anti-self-dual connections. -/
def charge (A : X → FormSpace) : ℝ := (Real.pi ^ 2)⁻¹ * ∫ x, F.chargeDensity A x ∂T.volume

/-- The charge does not change under gauge transformations. -/
theorem charge_gaugeTransform [I.Boundaryless] {u : X → ℍ[ℝ]} (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) : F.charge (F.gaugeTransform u A) = F.charge A := by
  simp only [charge, fun x => chargeDensity_gaugeTransform (hA.1.isDiffAt x) (hu.1.isSmoothAt x)
    (ne_zero_of_mem_gaugeGroup hu x)]

end FurtherProofs.Orbifold.QuaternionBundle
