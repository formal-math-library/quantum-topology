/-
Families of solutions between two times at which they are quiet.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Near
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Segments

A family of connections on the cylinder over a closed three-manifold is considered along a filter.
On a segment its members solve the equation of the slices, and near both ends of the segment they
have less and less energy and tend to critical classes.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.intervalCharge F A a b`: the charge between two
  times.
* `FurtherProofs.Orbifold.SliceDatum.IsCalmAt l A a s`: the connections `A n` tend to the
  class `s` near the times `a n`.
* `FurtherProofs.Orbifold.SliceDatum.IsSegment l A a b s s'`: segments.
* `FurtherProofs.Orbifold.SliceDatum.IsCalmBetween l A a b s`: segments without energy.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsSegment.tendsto_charge`: the charge of a segment.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (timeSlice translate)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

section Charge

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame J N 3}

/-- The charge of a connection on the cylinder between two times. -/
def QuaternionBundle.intervalCharge (F : QuaternionBundle T) (A : ℝ × N → FormSpace) (a b : ℝ) :
    ℝ :=
  (Real.pi ^ 2)⁻¹ * ∫ t in a..b, ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume

variable [CompactSpace N] {F : QuaternionBundle T} {A : ℝ × N → FormSpace}

/-- The charges of adjacent intervals. -/
theorem QuaternionBundle.IsConnection.intervalCharge_add (hA : F.cylinder.IsConnection A)
    (a b c : ℝ) : F.intervalCharge A a b + F.intervalCharge A b c = F.intervalCharge A a c := by
  have h1 : Continuous fun t => ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t y => F.cylinder.chargeDensity A (t, y))
      (QuaternionBundle.continuous_chargeDensity hA) isCompact_univ
  rw [intervalCharge, intervalCharge, intervalCharge, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (h1.intervalIntegrable _ _)
      (h1.intervalIntegrable _ _)]

omit [CompactSpace N] in
/-- The charges of translates. -/
theorem QuaternionBundle.IsConnection.intervalCharge_comp_translate
    (hA : F.cylinder.IsConnection A) (c a b : ℝ) :
    F.intervalCharge (A ∘ translate N c) a b = F.intervalCharge A (a + c) (b + c) := by
  rw [QuaternionBundle.intervalCharge, QuaternionBundle.intervalCharge,
    ← intervalIntegral.integral_comp_add_right]
  simp only [QuaternionBundle.chargeDensity_comp (F' := F.cylinder) (F := F.cylinder)
      (F.toMetricBundle.isIdentification_translate c) (mem_univ _) (hA.1.isDiffAt _)]
  rfl

/-- **The energy identity** for the charge. -/
theorem SliceTerm.IsSolutionOn.intervalCharge_eq [T2Space N] {S : SliceTerm F} {a b : ℝ}
    (hA : S.IsSolutionOn (Icc a b) A) (hab : a ≤ b) :
    F.intervalCharge A a b = (Real.pi ^ 2)⁻¹ * ((∫ t in a..b, F.sliceEnergy A t) +
      (S.function (timeSlice A b) - S.function (timeSlice A a))) := by
  rw [QuaternionBundle.intervalCharge,
    ← S.integral_sum_sq_add hA.isConnection hab hA.selfDualCurvature_add]
  rfl

end Charge

namespace SliceDatum

open FurtherProofs.InstantonKnot (timeSlice translate)

variable (N : SliceDatum J) {ι : Type*} (l : Filter ι) (A : ι → ℝ × N.Slice → FormSpace)

/-- The connections `A n` have less and less energy near the times `a n` and tend to the class
`s`. -/
structure IsCalmAt (a : ι → ℝ) (s : N.CriticalClass) : Prop where
  tendsto_energy {r : ℝ} : 0 ≤ r → Tendsto (fun n =>
    ∫ t in (a n - r)..(a n + r), N.bundle.sliceEnergy (A n) t) l (𝓝 0)
  isNear {δ : ℝ} : 0 < δ → ∀ᶠ n in l, N.IsNear δ (timeSlice (A n) (a n)) s

/-- The connections `A n` solve the equation of the slices between the times `a n` and `b n`. Near
these times they tend to the classes `s` and `s'`. -/
structure IsSegment (a b : ι → ℝ) (s s' : N.CriticalClass) : Prop where
  isConnection (n : ι) : N.bundle.cylinder.IsConnection (A n)
  isSolutionOn (r : ℝ) : ∀ᶠ n in l, N.term.IsSolutionOn (Ioo (a n - r) (b n + r)) (A n)
  le : ∀ᶠ n in l, a n ≤ b n
  left : N.IsCalmAt l A a s
  right : N.IsCalmAt l A b s'

/-- The connections `A n` have less and less energy between the times `a n` and `b n` and tend to
the class `s`. -/
structure IsCalmBetween (a b : ι → ℝ) (s : N.CriticalClass) : Prop extends
    N.IsSegment l A a b s s where
  tendsto_energy {r : ℝ} : 0 ≤ r → Tendsto (fun n =>
    ∫ t in (a n - r)..(b n + r), N.bundle.sliceEnergy (A n) t) l (𝓝 0)
  isNear {δ : ℝ} : 0 < δ → ∀ᶠ n in l, ∀ t ∈ Icc (a n) (b n), N.IsNear δ (timeSlice (A n) t) s

variable {N l A} {a b : ι → ℝ} {s s' : N.CriticalClass}

/-- **The charge of a segment** in the limit. -/
theorem IsSegment.tendsto_charge (h : N.IsSegment l A a b s s') {e : ℝ}
    (he : Tendsto (fun n => ∫ t in a n..b n, N.bundle.sliceEnergy (A n) t) l (𝓝 e)) :
    Tendsto (fun n => N.bundle.intervalCharge (A n) (a n) (b n)) l
      (𝓝 ((Real.pi ^ 2)⁻¹ * (e + (N.value s' - N.value s)))) := by
  have h1 {c : ι → ℝ} {s : N.CriticalClass} (hc : N.IsCalmAt l A c s) :
      Tendsto (fun n => N.term.function (timeSlice (A n) (c n))) l (𝓝 (N.value s)) := by
    set K := N.term.bound * N.frame.volume.real univ
    have hK : 0 ≤ K := by positivity
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [hc.isNear (by positivity : 0 < δ / (K + 1))] with n hn
    have h2 := hn.abs_function_sub_le
      ((h.isConnection n).isConnectionPath_timeSlice.isConnection (c n))
    rw [Real.dist_eq]
    refine h2.trans_lt ?_
    have h3 : (N.term.bound : ℝ) * (δ / (K + 1)) * N.frame.volume.real univ =
        δ * (K / (K + 1)) := by ring
    rw [h3]
    exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (lt_add_one K))
  refine ((he.add ((h1 h.right).sub (h1 h.left))).const_mul _).congr' ?_
  filter_upwards [h.isSolutionOn 1, h.le] with n hn hab
  exact ((hn.mono (Icc_subset_Ioo (by linarith) (by linarith))).intervalCharge_eq hab).symm

end SliceDatum

end FurtherProofs.Orbifold
