/-
Families of equations without solutions of small dimension, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks

/-!
# Dimensions of solutions over orbifolds

The solutions of a family of equations, with parameters in a set, have at least a given dimension.
For a regular family this is the dimension zero.

## Main definition

* `FurtherProofs.Orbifold.Family.HasDimensionsFrom`.
-/

open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- The solutions with parameters in `U` have at least the dimension `m`. -/
def Family.HasDimensionsFrom {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (P : Family F Λ)
    (W : F.Ends N ε) (U : Set Λ) (m : ℤ) : Prop :=
  ∀ ⦃x : ∀ k, (N k).CriticalClass⦄ ⦃d : ℤ⦄, ∀ z ∈ (P.problem fun _ _ => ()).solutions
    (W.ofDimension (P.problem fun _ _ => ()) x d), z.1 ∈ U → m ≤ d

end FurtherProofs.Orbifold
