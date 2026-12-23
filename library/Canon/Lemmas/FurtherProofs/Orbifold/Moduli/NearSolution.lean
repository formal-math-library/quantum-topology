/-
Solutions of the equation of anti-self-duality over a cylinder near a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# Solutions near a connection over a cylinder

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsNearSolution S A a`: the equation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (headForm timeSlice)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A a : ℝ × N → FormSpace}

/-- **The equation near the connection `A`** over the cylinder: the connection `A + a` has the same
perturbed self-dual curvature as `A`, and `a` satisfies the gauge fixing condition. -/
structure SliceTerm.IsNearSolution (S : SliceTerm F) (A a : ℝ × N → FormSpace) : Prop where
  isConnection : F.cylinder.IsConnection a
  equation (p : ℝ × N) : F.cylinder.deformation A a p + (1 / 2 : ℝ) • formBracket (a p) (a p) +
    headForm 3 ℍ[ℝ] (S.toFun (timeSlice (A + a) p.1) p.2 - S.toFun (timeSlice A p.1) p.2) = 0

end FurtherProofs.Orbifold
