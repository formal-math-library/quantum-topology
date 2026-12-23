/-
Families of solutions on a cylinder which break into trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Segment
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Close
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Solution
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Chains of trajectories

A family of solutions on longer and longer pieces of the cylinder over a closed three-manifold
breaks into trajectories: the solutions are near one critical class up to some time, around which
they converge to a trajectory, up to bubbles; then they are near the next class, and so on.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.IsTrajectoryLimit l A T s s' B k`: the connections `A n`
  converge to the trajectory `B` up to bubbles of the index `2 * k`.
* `FurtherProofs.Orbifold.SliceDatum.IsChain l A b s' a s q`: the connections `A n` break
  into trajectories between the times `a n` and `b n`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open FurtherProofs.InstantonKnot (timeSlice translate)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J) {ι : Type*}

/-- In the windows of the size `T n` the connections `A n` on the cylinder converge to a trajectory
`B` from the class `s` to the class `s'`, up to bubbles of the index `2 * k`. -/
structure IsTrajectoryLimit (l : Filter ι) (A : ι → ℝ × N.Slice → FormSpace) (T : ι → ℝ)
    (s s' : N.CriticalClass) (B : ℝ × N.Slice → FormSpace) (k : ℕ) : Prop where
  isSolutionOn : N.term.IsSolutionOn univ B
  exists_norm_le : ∃ C, ∀ p, ‖B p‖ ≤ C
  mem_between : B ∈ N.cylinder.between (fun _ => s) fun _ => s'
  integrable : Integrable (N.bundle.cylinder.chargeDensity B) N.frame.cylinder.volume
  exists_isNear {δ : ℝ} : 0 < δ → ∃ R, ∀ᶠ n in l,
    (∀ t ∈ Icc (-T n) (-R), N.IsNear δ (timeSlice (A n) t) s) ∧
      ∀ t ∈ Icc R (T n), N.IsNear δ (timeSlice (A n) t) s'
  tendsto_charge : Tendsto (fun n => N.bundle.intervalCharge (A n) (-T n) (T n)) l
    (𝓝 (N.bundle.cylinder.charge B + k / 2))
  exists_isClose {δ : ℝ≥0∞} : k = 0 → 0 < δ → ∀ᶠ n in l, ∃ A', N.bundle.cylinder.IsConnection A' ∧
    (∀ p, |p.1| ≤ T n → A' p = A n p) ∧ ∃ g ∈ N.bundle.cylinder.gaugeGroup,
      N.frame.cylinder.IsClose ∅ (N.bundle.cylinder.gaugeTransform g A') B δ

/-- Between the times `a n` and `b n` the connections `A n` are near the class `s` up to some time,
around which they converge to a trajectory, then near its other limit, and so on up to the class
`s'`. The sum of the charges of the trajectories and bubbles is `q`. -/
inductive IsChain (l : Filter ι) (A : ι → ℝ × N.Slice → FormSpace) (b : ι → ℝ)
    (s' : N.CriticalClass) : (ι → ℝ) → N.CriticalClass → ℝ → Prop
  | calm {a : ι → ℝ} : N.IsCalmBetween l A a b s' → IsChain l A b s' a s' 0
  | step {a t T : ι → ℝ} {s u : N.CriticalClass} {B : ℝ × N.Slice → FormSpace} {k : ℕ} {q : ℝ} :
    N.IsCalmBetween l A a (fun n => t n - T n) s → Tendsto T l atTop →
    N.IsTrajectoryLimit l (fun n => A n ∘ translate N.Slice (t n)) T s u B k →
    (k = 0 → s = u → 0 < N.bundle.cylinder.charge B) →
    IsChain l A b s' (fun n => t n + T n) u q →
      IsChain l A b s' a s (N.bundle.cylinder.charge B + k / 2 + q)

end FurtherProofs.Orbifold.SliceDatum
