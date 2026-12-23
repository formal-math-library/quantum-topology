/-
Broken limits at many times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism

/-!
# Broken limits at many times

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.IsDegree c δ`: the numbers `δ` give the dimensions of
  the trajectories modulo `ν`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {ι : Type*} {l : Ultrafilter ι}

namespace SliceDatum

variable {N : SliceDatum J} {ν : ℕ}

variable (N) in
/-- The dimension of a trajectory is the difference of the degrees `δ` of its limits modulo `ν`,
if the numbers `c` and the charges give the dimensions. -/
def IsDegree (c : N.CriticalClass → N.CriticalClass → ℝ) (δ : N.CriticalClass → ZMod ν) : Prop :=
  ∀ ⦃s t : N.CriticalClass⦄ ⦃B : ℝ × N.Slice → FormSpace⦄ ⦃d : ℕ⦄, N.term.IsSolutionOn univ B →
    B ∈ N.cylinder.between (fun _ => s) (fun _ => t) → 4 * N.bundle.cylinder.charge B + c s t = d →
      (d : ZMod ν) = δ s - δ t

end SliceDatum

end FurtherProofs.Orbifold
