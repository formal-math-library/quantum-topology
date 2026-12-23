/-
Perturbed equations of anti-self-duality whose solutions of small dimension are regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Regular equations

The solutions of small dimension on a four-manifold with ends form manifolds if they are regular.
Sequences of them may lose trajectories at the ends, so these have to be regular as well.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.problem P`: the equation with the perturbation `P`,
  without parameters and further conditions.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo W P d`: its solutions and the
  trajectories at the ends are regular up to the dimension `d`.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The equation with the perturbation `P`, without parameters and further conditions. -/
abbrev Perturbation.problem (P : Perturbation F) : Problem F.theory Unit Unit :=
  (P.family Unit).problem fun _ _ => ()

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- Far out the perturbation `P` is that of the slices.  These are regular, and so are the solutions
and the trajectories at the ends up to the dimension `d`. -/
structure QuaternionBundle.Ends.IsRegularUpTo (W : F.Ends N ε) (P : Perturbation F) (d : ℤ) :
    Prop where
  isMorse (k : κ) : (N k).IsMorse
  isCylindrical : (P.family Unit).IsCylindrical W
  isRegularTo (x : ∀ k, (N k).CriticalClass) :
    P.problem.IsRegularTo {z | z.2 ∈ W.withLimits x} d
  isRegularTo_perturbation (k : κ) (s t : (N k).CriticalClass) :
    (N k).perturbation.problem.IsRegularTo
      {z | z.2 ∈ (N k).cylinder.withLimits (SliceDatum.limits s t)} d

end FurtherProofs.InstantonKnot
