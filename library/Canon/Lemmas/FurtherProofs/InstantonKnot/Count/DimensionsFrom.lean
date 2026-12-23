/-
Families of equations without solutions of small dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Breaks

/-!
# Dimensions of solutions

The solutions of a family of equations, with parameters in a set, have at least a given dimension.
For a regular family this is the dimension zero.

## Main definition

* `FurtherProofs.InstantonKnot.Family.HasDimensionsFrom`.
-/

open scoped Manifold ContDiff
open Manifold
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- The solutions with parameters in `U` have at least the dimension `m`. -/
def Family.HasDimensionsFrom {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (P : Family F Λ)
    (W : F.Ends N ε) (U : Set Λ) (m : ℤ) : Prop :=
  ∀ ⦃x : ∀ k, (N k).CriticalClass⦄ ⦃d : ℤ⦄, ∀ z ∈ (P.problem fun _ _ => ()).solutions
    (W.ofDimension (P.problem fun _ _ => ()) x d), z.1 ∈ U → m ≤ d

end FurtherProofs.InstantonKnot
