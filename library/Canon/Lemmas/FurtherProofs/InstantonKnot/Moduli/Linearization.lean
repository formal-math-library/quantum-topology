/-
The linearised problem is the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator

/-!
# The linearised problem

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.linearization_apply`: the linearised problem is the
  linearised equation.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}

/-- The linearised problem is the linearised equation. -/
theorem linearization_apply (hL : P.problem.IsLinearization ((), A) L) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (y : Unit × F.imaginaryForms.jets) : L y = (P.sliceDeriv hA hb hC 0 y.2, ()) :=
  Prod.ext (Family.linearization_apply_zero (P := P.family Unit) (fun _ => rfl)
    (P.family_term ()).symm hA hL hb hC y.2) rfl

end FurtherProofs.InstantonKnot.Perturbation
