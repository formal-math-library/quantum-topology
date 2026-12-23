/-
The numbers of trajectories with a clock in a region.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Basic

/-!
# Trajectories with a clock

Trajectories may be translated in time.  A condition `h = 0` on the fields on the cylinder, a clock,
singles out some of the translates.  These are counted in the region `b < 0`, with the signs of the
differential.  On a cobordism a clock is a condition on a family of monopoles.  The values of a
clock are numbers or vectors.

## Main definitions

* `FurtherProofs.MonopoleKnot.CountedDatum.clockEntries N h b s t`: the number of trajectories.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.clockEntries V hP h b s t`: the number of
  monopoles.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- The number of trajectories from `s` to `t` with the clock `h = 0` in the region `b < 0`. -/
def CountedDatum.clockEntries (N : CountedDatum) (h : (ℝ × N.Slice → PairSpace) → Φ)
    (b : (ℝ × N.Slice → PairSpace) → ℝ) (s t : N.CriticalClass) : ℤ :=
  ((N.family Unit).problem fun _ => h).number
    {z | z.2 ∈ withLimits N.cylinder.toEnd (SliceDatum.limits s t) ∧ b z.2 < 0}
      (N.normalSigns.signs (SliceDatum.limits s t)).sgn

/-- The number of monopoles from `s` to `t` with the clock `h = 0` in the region `b < 0`. -/
def SpincBundle.Continuation.clockEntries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
    (V : S.Continuation N N') {P : S.Family Unit} (hP : P.IsCylindrical V)
    (h : (M → PairSpace) → Φ) (b : (M → PairSpace) → ℝ) (s : N.CriticalClass)
    (t : N'.CriticalClass) : ℤ :=
  (P.problem fun _ => h).number {z | z.2 ∈ withLimits (Ends.toEnd V) (limits s t) ∧ b z.2 < 0}
    (V.signs.signs hP (limits s t)).sgn

end FurtherProofs.MonopoleKnot
