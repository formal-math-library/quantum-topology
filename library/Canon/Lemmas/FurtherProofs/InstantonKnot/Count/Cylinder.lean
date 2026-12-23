/-
The equation of anti-self-duality on the cylinder over a datum.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlicePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One

/-!
# The equation on a cylinder

A perturbation of the equation is a constant family.  On the cylinder over a closed three-manifold
with a perturbation of the Chern-Simons function the solutions are the trajectories of its gradient.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.family Q Λ`: the constant family.
* `FurtherProofs.InstantonKnot.SliceDatum.family Λ`: the equation on the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.isAdapted_family`: on the ends the perturbation is that
  of the slices.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- A perturbation as a constant family. -/
def Perturbation.family (Q : Perturbation F) (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    Family F Λ where
  metric _ := 1
  isSmoothFamily_metric := MetricFrame.isSmoothFamily_const 1
  core := ∅
  isCompact_core := isCompact_empty
  metric_eq_one _ _ _ := rfl
  fixedTerm := Q
  Index := Empty
  localTerm := Empty.elim
  hasCompactDomain := Empty.rec
  support_subset := Empty.rec
  coefficient := Empty.elim
  contDiff_coefficient := Empty.rec
  isSeparated _ _ := .inl (.of_forall fun _ => rfl)

/-- The term of a constant family. -/
theorem Perturbation.family_term {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (Q : Perturbation F) (l : Λ) : (Q.family Λ).term l = Q.toFun :=
  funext fun _ => funext fun _ => add_zero _

end Family

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J)

instance : SecondCountableTopology N.Slice :=
  have := J.secondCountableTopology
  ChartedSpace.secondCountable_of_sigmaCompact H N.Slice

/-- The perturbation of the equation on the cylinder. -/
def perturbation : Perturbation N.bundle.cylinder :=
  N.term.perturbation (fun _ => 1) contDiff_const fun k => ⟨1, fun t => by
    rw [iteratedDeriv_const]
    split_ifs <;> simp⟩

variable (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The equation on the cylinder, as a constant family. -/
def family : Family N.bundle.cylinder Λ := N.perturbation.family Λ

/-- On the ends of the cylinder the perturbation is that of the slices. -/
theorem isAdapted_family : (N.family Λ).IsAdapted N.cylinder := by
  refine ⟨0, fun k A _ t y _ => ?_⟩
  rcases k with k | k
  · exact one_smul ℝ _
  · exact one_smul ℝ _

end SliceDatum

end FurtherProofs.InstantonKnot
