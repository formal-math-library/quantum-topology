/-
Connections on a long neck, seen from both ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Segment

/-!
# Both views of a long neck

A long neck is a part of a cylindrical end on either side.  A connection there is given by two
connections on the cylinder, which differ by a shift of the time.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.AgreeOnNeck N c D C`: the connections `D` and `C` agree
  on a neck of the length `c`.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AgreeOnNeck.integral_sliceEnergy`: the energy between two
  times, seen from the other end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isCalmAt`: ends are calm at quiet times.
-/

open scoped Topology
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle
open FurtherProofs.InstantonKnot (timeSlice translate)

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

end AgreeOnNeck

end SliceDatum

variable [J.Boundaryless] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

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

end FurtherProofs.Orbifold
