/-
Connections on a long neck, seen from both ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Segment

/-!
# Both views of a long neck

A long neck is a part of a cylindrical end on either side.  A connection there is given by two
connections on the cylinder, which differ by a shift of the time.  If it is calm at two times, which
are measured from the two sides, then the part between them is a segment.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.AgreeOnNeck N c D C`: the connections `D` and `C` agree
  on a neck of the length `c`.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.AgreeOnNeck.isSegment`: the segment.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isCalmAt`: ends are calm at quiet times.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace SliceDatum

/-- The connection `D` on the cylinder is, on a neck of the length `c`, the connection `C` seen from
the other end. -/
structure AgreeOnNeck (N : SliceDatum J) (c : ℝ) (D C : ℝ × N.Slice → FormSpace) : Prop where
  isConnection_left : N.bundle.cylinder.IsConnection D
  isConnection_right : N.bundle.cylinder.IsConnection C
  eventuallyEq (p : ℝ × N.Slice) : p.1 ∈ Icc 4 (c - 4) → D =ᶠ[𝓝 p] C ∘ translate N.Slice (-c)

variable {N : SliceDatum J} [J.Boundaryless]

namespace AgreeOnNeck

section One

variable {c : ℝ} {D C : ℝ × N.Slice → FormSpace} (h : N.AgreeOnNeck c D C)
include h

theorem sliceEnergy_eq {t : ℝ} (ht : t ∈ Icc 4 (c - 4)) :
    N.bundle.sliceEnergy D t = N.bundle.sliceEnergy C (t + -c) := by
  rw [← h.isConnection_right.sliceEnergy_comp_translate]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [curvature_congr (h.eventuallyEq (t, y) ht)])

/-- The energy between two times, seen from the other end. -/
theorem integral_sliceEnergy {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) (hb : b ≤ c - 4) :
    ∫ t in a..b, N.bundle.sliceEnergy D t =
      ∫ t in (a + -c)..(b + -c), N.bundle.sliceEnergy C t := by
  rw [← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun t ht => h.sliceEnergy_eq ?_
  rw [uIcc_of_le hab] at ht
  exact ⟨ha.trans ht.1, ht.2.trans hb⟩

/-- The energy on a piece of the neck. -/
theorem abs_integral_left_le {a b : ℝ} (hab : a ≤ b) (hb : a + b ≤ c) :
    |∫ t in a..b, N.bundle.sliceEnergy D t| ≤ ∫ t in a..(c - a), N.bundle.sliceEnergy D t := by
  have h0 (t : ℝ) := N.bundle.sliceEnergy_nonneg D t
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab fun t _ => h0 t)]
  exact intervalIntegral.integral_mono_interval le_rfl hab (by linarith) (ae_of_all _ h0)
    (h.isConnection_left.continuous_sliceEnergy.intervalIntegrable _ _)

/-- The energy on a piece of the neck, seen from the other end. -/
theorem abs_integral_right_le {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) (hb : a + b ≤ c) :
    |∫ t in -a..-b, N.bundle.sliceEnergy C t| ≤ ∫ t in a..(c - a), N.bundle.sliceEnergy D t := by
  have h1 : ∫ t in -b..-a, N.bundle.sliceEnergy C t =
      ∫ t in (c - b)..(c - a), N.bundle.sliceEnergy D t := by
    rw [h.integral_sliceEnergy (by linarith) (by linarith) (by linarith)]
    congr 1 <;> ring
  have h0 (t : ℝ) := N.bundle.sliceEnergy_nonneg D t
  rw [intervalIntegral.integral_symm, abs_neg, h1, abs_of_nonneg
    (intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t)]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl (ae_of_all _ h0)
    (h.isConnection_left.continuous_sliceEnergy.intervalIntegrable _ _)

end One

variable {ι : Type*} {l : Filter ι} {c t t' : ι → ℝ} {D C : ι → ℝ × N.Slice → FormSpace}
  {u u' : N.CriticalClass}

/-- **The neck between two calm times** is a segment. -/
theorem isSegment (h : ∀ i, N.AgreeOnNeck (c i) (D i) (C i)) (ht : Tendsto t l atTop)
    (ht' : Tendsto t' l atTop) (htc : ∀ᶠ i in l, t i + t' i ≤ c i) (hD : N.IsCalmAt l D t u)
    (hC : N.IsCalmAt l C (fun i => -t' i) u')
    (hs : ∃ R, ∀ᶠ i in l, N.term.IsSolutionOn (Ioo R (c i - R)) (D i)) :
    N.IsSegment l D t (fun i => c i - t' i) u u' where
  isConnection i := (h i).isConnection_left
  isSolutionOn b := by
    obtain ⟨R, hR⟩ := hs
    filter_upwards [hR, ht.eventually_ge_atTop (R + b), ht'.eventually_ge_atTop (R + b)]
      with i h1 h2 h3
    exact h1.mono (Ioo_subset_Ioo (by linarith) (by linarith))
  le := htc.mono fun i hi => by linarith
  left := hD
  right :=
    { tendsto_energy {b} hb := by
        refine (hC.tendsto_energy hb).congr' ?_
        filter_upwards [ht.eventually_ge_atTop (b + 4), ht'.eventually_ge_atTop (b + 4), htc]
          with i h1 h2 h3
        rw [(h i).integral_sliceEnergy (by linarith) (by linarith) (by linarith)]
        congr 1 <;> ring
      isNear {δ} hδ := by
        filter_upwards [hC.isNear hδ, ht.eventually_ge_atTop 4, ht'.eventually_ge_atTop 4, htc]
          with i h1 h2 h3 h4
        have h5 : timeSlice (D i) (c i - t' i) = timeSlice (C i) (-t' i) := funext fun y => by
          have h5 := ((h i).eventuallyEq (c i - t' i, y) ⟨by linarith, by linarith⟩).eq_of_nhds
          have h6 : translate N.Slice (-c i) (c i - t' i, y) = (-t' i, y) :=
            Prod.ext (show c i - t' i + -c i = -t' i by ring) rfl
          rw [timeSlice, h5, Function.comp_apply, h6, timeSlice]
        exact h5 ▸ h1 }

end AgreeOnNeck

end SliceDatum

variable [J.Boundaryless] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **Ends at quiet times** are calm. -/
theorem QuaternionBundle.Ends.isCalmAt (W : F.Ends N ε) {k : κ} {ι : Type*} {l : Filter ι}
    {A : ι → M → FormSpace} {t : ι → ℝ} {D : ι → ℝ × (N k).Slice → FormSpace}
    {u : (N k).CriticalClass} (hA : ∀ i, F.IsConnection (A i))
    (hD : ∀ i, (N k).bundle.cylinder.IsConnection (D i))
    (hDA : ∀ i (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D i =ᶠ[𝓝 p] A i ∘ (W.endAt k).map)
    (ht : Tendsto t l atTop)
    (hq : ∀ b, Tendsto (fun i => ∫⁻ x in {x | |W.time x - t i| ≤ b},
      F.endDensity W.time (A i) x ∂T.volume) l (𝓝 0))
    (hu : ∀ δ > 0, ∀ᶠ i in l, (N k).IsNear δ ((W.toEnd k).slice (A i) (ε k * t i)) u) :
    (N k).IsCalmAt l D (fun i => ε k * t i) u where
  tendsto_energy {b} hb := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq b)
        (.of_forall fun _ => zero_le) ((ht.eventually_ge_atTop (b + 1)).mono fun i hi =>
          (W.ofReal_integral_sliceEnergy_le (hA i) (hD i) (hDA i) hb hi).trans
            (lintegral_mono_set inter_subset_left)))
    exact h1.congr fun i => ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (by linarith)
      fun t _ => sliceEnergy_nonneg _ _)
  isNear {δ} hδ := by
    filter_upwards [hu δ hδ, ht.eventually_ge_atTop 1] with i h1 h2
    have h3 : timeSlice (D i) (ε k * t i) = (W.toEnd k).slice (A i) (ε k * t i) := funext fun y =>
      congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) (hDA i _ (by
        show 1 ≤ ε k * (ε k * t i)
        rwa [← mul_assoc, W.sign_mul_self, one_mul])).eq_of_nhds
    exact h3 ▸ h1

end FurtherProofs.InstantonKnot
