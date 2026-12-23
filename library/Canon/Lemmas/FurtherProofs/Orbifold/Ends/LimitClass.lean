/-
Limits of connections on the single ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalEquivalence

/-!
# Limits on single ends

A connection over a four-orbifold with cylindrical ends has given limits if this is true on each
end, where the gauge transformations need only be defined on this end.  So the limits of connections
over different orbifolds with the same ends may be compared.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.HasLimitClass`: the limit on one half of the cylinder.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.mem_withLimits_iff_forall`: single ends.
-/

open scoped Quaternion Topology
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- On the half of the cylinder where `ε * t` is positive the connection `A` tends to the class `x`
of critical connections, up to a gauge transformation which is defined far out. -/
def SliceDatum.HasLimitClass (N : SliceDatum J) (ε : ℝ) (A : ℝ × N.Slice → FormSpace)
    (x : N.CriticalClass) : Prop :=
  ∃ (B : {B // N.term.IsCritical B}) (v : ℝ × N.Slice → ℍ[ℝ]) (t C : ℝ), ⟦B⟧ = x ∧ 0 ≤ t ∧
    (∀ p, t < ε * p.1 → (N.bundle.cylinder.IsSmoothAt v p ∧ ‖v p‖ = 1) ∧
      ‖N.bundle.cylinder.gaugeTransform v A p - liftForm (B.1 p.2)‖ ≤ C) ∧
    MemLp (fun p => N.bundle.cylinder.gaugeTransform v A p - liftForm (B.1 p.2)) 2
      (N.frame.cylinder.volume.restrict {p | t < ε * p.1})

/-- The limit only depends on the connection for positive `ε * t`. -/
theorem SliceDatum.HasLimitClass.congr {N : SliceDatum J} {ε : ℝ} {A A' : ℝ × N.Slice → FormSpace}
    {x : N.CriticalClass} (h : N.HasLimitClass ε A x) (hA : ∀ p, 0 < ε * p.1 → A p = A' p) :
    N.HasLimitClass ε A' x := by
  obtain ⟨B, v, t, C, hB, ht, h1, h2⟩ := h
  have h3 {p : ℝ × N.Slice} (hp : t < ε * p.1) :
      N.bundle.cylinder.gaugeTransform v A p = N.bundle.cylinder.gaugeTransform v A' p :=
    gaugeTransform_apply_congr _ (hA p (ht.trans_lt hp))
  refine ⟨B, v, t, C, hB, ht, fun p hp => ⟨(h1 p hp).1, h3 hp ▸ (h1 p hp).2⟩, h2.ae_eq ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
    (measurable_const.mul measurable_fst))] with p hp
  rw [h3 hp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Transforms of a connection on an end. -/
private theorem gaugeTransform_map {N : SliceDatum J} {ε : ℝ} (e : F.EndAt N ε) {u : M → ℍ[ℝ]}
    {v : ℝ × N.Slice → ℍ[ℝ]} {p : ℝ × N.Slice} (hp : p ∈ e.map.source)
    (hu : F.IsSmoothAt u (e.map p)) (hv : u ∘ e.map =ᶠ[𝓝 p] v) (A : M → FormSpace) :
    F.gaugeTransform u A (e.map p) = N.bundle.cylinder.gaugeTransform v (A ∘ e.map) p := by
  rw [← gaugeTransform_congr hv]
  exact PiLp.ext fun i => congrArg (fun d => (u (e.map p))⁻¹ * A (e.map p) i * u (e.map p) +
    (u (e.map p))⁻¹ * d) (e.isIdentification.deriv_comp hp hu.isDiffAt i).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **The limits on the ends**: the connection has these limits if this is true on each end. -/
theorem QuaternionBundle.Ends.mem_withLimits_iff_forall (W : F.Ends N ε) {A : M → FormSpace}
    (hA : F.IsConnection A) {x : ∀ k, (N k).CriticalClass} :
    A ∈ W.withLimits x ↔ ∀ k, (N k).HasLimitClass (ε k) (A ∘ (W.endAt k).map) (x k) := by
  have hI (k : κ) := (W.endAt k).isIdentification.toIsIdentification
  constructor
  · rintro ⟨A₀, R, hA₀, ⟨u, hu, hn⟩, hc⟩ k
    obtain ⟨B, hBx, hB⟩ := hc k
    obtain ⟨C, hC⟩ := hn.exists_norm_le
    have h1 {p : ℝ × (N k).Slice} (hp : max R 0 < ε k * p.1) :
        p ∈ (W.endAt k).map.source :=
      ((W.endAt k).mem_source_map p).2 ((le_max_right _ _).trans_lt hp)
    have h2 {p : ℝ × (N k).Slice} (hp : max R 0 < ε k * p.1) :
        F.gaugeTransform u A ((W.endAt k).map p) - A₀ ((W.endAt k).map p) =
          (N k).bundle.cylinder.gaugeTransform (u ∘ (W.endAt k).map) (A ∘ (W.endAt k).map) p -
            liftForm (B.1 p.2) :=
      congrArg₂ _ (gaugeTransform_map (W.endAt k) (h1 hp) (hu.1.isSmoothAt _) .rfl A)
        (hB p.1 p.2 ((le_max_left _ _).trans_lt hp))
    have h3 : MemLp (fun y => F.gaugeTransform u A y - A₀ y) 2
        (((N k).frame.cylinder.volume.restrict (W.endAt k).map.source).map (W.endAt k).map) := by
      rw [(hI k).map_restrict]
      exact hn.memLp_two.restrict _
    refine ⟨B, u ∘ (W.endAt k).map, max R 0, C, hBx, le_max_right _ _, fun p hp =>
      ⟨⟨((W.endAt k).isIdentification.isSmoothAt_comp_iff (h1 hp)).2 (hu.1.isSmoothAt _), hu.2 _⟩,
        h2 hp ▸ hC _⟩, ((h3.comp_of_map (hI k).aemeasurable).mono_measure
          (Measure.restrict_mono (fun p hp => h1 hp) le_rfl)).ae_eq ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
      (measurable_const.mul measurable_fst))] with p hp using h2 hp
  · intro h
    have := Fintype.ofFinite κ
    choose B v t C hB ht h1 h2 using h
    obtain ⟨t₀, ht₀⟩ := (finite_range t).bddAbove
    obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
    obtain ⟨w, hw⟩ := W.isEndSystem.exists_map_eq_apply v
    obtain ⟨B₀, hB₀⟩ := W.isEndSystem.exists_map_eq_apply fun k p => liftForm ((B k).1 p.2)
    have h3 {y : M} (hy : max t₀ 0 < W.time y) : ∃ k, ∃ p ∈ (W.endAt k).map.source,
        t k < ε k * p.1 ∧ (W.endAt k).map p = y := by
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right _ _).trans_lt hy)
      refine ⟨k, p, hp, ((ht₀ ⟨k, rfl⟩).trans (le_max_left _ _)).trans_lt (hy.trans_eq ?_), rfl⟩
      exact W.isEndSystem.apply_map k p hp
    have h4 {k : κ} {p : ℝ × (N k).Slice} (hp : p ∈ (W.endAt k).map.source) (ht : t k < ε k * p.1) :
        F.IsSmoothAt w ((W.endAt k).map p) ∧ ‖w ((W.endAt k).map p)‖ = 1 ∧
          F.gaugeTransform w A ((W.endAt k).map p) - B₀ ((W.endAt k).map p) =
            (N k).bundle.cylinder.gaugeTransform (v k) (A ∘ (W.endAt k).map) p -
              liftForm ((B k).1 p.2) := by
      have h5 : w ∘ (W.endAt k).map =ᶠ[𝓝 p] v k := by
        filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq using hw k q hq
      have h6 := ((W.endAt k).isIdentification.isSmoothAt_comp_iff hp).1
        ((h1 k p ht).1.1.congr_of_eventuallyEq h5)
      exact ⟨h6, (congrArg _ (hw k p hp)).trans (h1 k p ht).1.2,
        congrArg₂ _ (gaugeTransform_map (W.endAt k) hp h6 h5 A) (hB₀ k p hp)⟩
    have h5 (k : κ) : MemLp ((W.endAt k).map.target.indicator ({p | t k < ε k * p.1}.indicator
        (fun p => (N k).bundle.cylinder.gaugeTransform (v k) (A ∘ (W.endAt k).map) p -
          liftForm ((B k).1 p.2)) ∘ (W.endAt k).map.symm)) 2 T.volume :=
      (hI k).symm.memLp_indicator_comp ((memLp_indicator_iff_restrict
        (measurableSet_lt measurable_const (measurable_const.mul measurable_fst))).2 (h2 k))
    have hL := (memLp_finsetSum Finset.univ fun k _ => h5 k).restrict {y | max t₀ 0 < W.time y}
    refine mem_withLimits_of_far (Φ := W.toEnd) (B := B₀) (w := w) (t := max t₀ 0) (C := C₀)
      (R := 0) W.isEndSystem hA (fun k => ⟨B k, hB k, fun s y hs => hB₀ k (s, y)
        (((W.endAt k).mem_source_map _).2 hs)⟩) (fun y hy => ?_) (hL.ae_eq ?_)
    · obtain ⟨k, p, hp, ht, rfl⟩ := h3 hy
      obtain ⟨h5, h6, h7⟩ := h4 hp ht
      exact ⟨⟨h5, h6⟩, h7 ▸ (h1 k p ht).2.trans (hC₀ ⟨k, rfl⟩)⟩
    · filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
        W.isEndSystem.contMDiff.continuous.measurable)] with y hy
      obtain ⟨k, p, hp, ht, rfl⟩ := h3 hy
      have hk := (W.endAt k).map.map_source hp
      have h6 (l : κ) (hl : l ≠ k) : (W.endAt k).map p ∉ (W.endAt l).map.target :=
        fun h => disjoint_left.1 (W.isEndSystem.disjoint hl) h hk
      rw [(h4 hp ht).2.2, Finset.sum_eq_single k (fun l _ hl => indicator_of_notMem (h6 l hl) _)
        (by simp), indicator_of_mem hk, Function.comp_apply, (W.endAt k).map.left_inv hp,
        indicator_of_mem (s := {p : ℝ × (N k).Slice | t k < ε k * p.1}) ht]

end FurtherProofs.Orbifold
