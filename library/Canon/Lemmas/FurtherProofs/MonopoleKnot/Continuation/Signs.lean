/-
The orientations of continuations come from signs in normal form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Basic

/-!
# Orientations of continuations

The orientations of the linearised monopole equations on a four-manifold which leads from one datum
to another come from signs in normal form for all limits.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_signs_eq`
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}

/-- **The orientations come from signs in normal form.** -/
theorem exists_signs_eq (W : S.Continuation N N') :
    ∃ (ρ : ∀ k, (slices N N' k).metric.FormTerm) (o : FormSigns T)
      (σ : W.NormalSigns (fun _ => 0) parity (endSigns N N') ρ o),
      W.signs = (σ.areClassSigns isRegular_slices (orientations N N') parity_eq).signSystem
        isRegular_slices :=
  ⟨_, _, _, rfl⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
