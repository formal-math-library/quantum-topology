/-
Gauge transforms of pairs near monopoles on the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.LimitTransforms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NearLimits

/-!
# Gauge transforms of pairs near monopoles

Pairs over a four-manifold with ends may be near monopoles of the slices.  A gauge transformation
that does not depend on the time far out carries them to pairs near the transforms of the monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.turn_mem_near`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {A B : ∀ k, (N k).Monopole} {v : M → PairSpace}

/-- **Transforms of pairs near monopoles** are near their transforms, if the gauge transformation
does not depend on the time far out. -/
theorem SpincBundle.Ends.turn_mem_near (hv : v ∈ W.near A) (g : boundedGaugeGroup T)
    {h : ∀ k, (N k).Slice → ℂ} (hh : ∀ k, h k ∈ gaugeGroup (N k).Slice) {R : ℝ}
    (hg : ∀ k t y, R < ε k * t → (g.1 (W.map k (t, y)) : ℂ) = h k y)
    (hB : ∀ k, gaugeField (N k).isLocalFrameOn (N k).field (h k) (A k).1 = (B k).1) :
    turn g v ∈ W.near B := by
  obtain ⟨v₀, R₀, hv₀, h1, h2⟩ := hv
  have hgs : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (g.1 x : ℂ) := g.2.1
  have h3 (x : M) : turn g v x - turn g v₀ x = turnPair (g.1 x) (v x - v₀ x) := by
    rw [turn_apply, turn_apply, sub_sub_sub_cancel_right, map_sub]
  refine ⟨turn g v₀, max R₀ (max R 0), S.isSmooth_gauge hv₀ hgs fun x => (g.1 x).norm_coe,
    ⟨?_, ?_⟩, fun k t ht => ?_⟩
  · refine (Lp.memLp (turnLp g h1.memLp_two.toLp)).ae_eq ?_
    filter_upwards [coeFn_turnLp g h1.memLp_two.toLp, h1.memLp_two.coeFn_toLp] with x h4 h5
    rw [h4, h5, h3]
  · exact h1.exists_norm_le.imp fun C hC x => by
      rw [h3, norm_turnPair_apply]
      exact hC x
  · obtain ⟨ht1, ht2⟩ := max_lt_iff.1 ht
    obtain ⟨ht2, ht3⟩ := max_lt_iff.1 ht2
    obtain ⟨h4, h5⟩ := h2 k t ht1
    set e := W.toEnd k
    have hk : t ∈ e.times := (e.mem_times t).2 ht3
    refine ⟨funext fun y => ?_, ?_⟩
    · have hp : (t, y) ∈ e.map.source := (e.toMetricEnd.mem_source_map _).2 ht3
      have h6 : (fun x => (g.1 x : ℂ)) ∘ e.map =ᶠ[𝓝 (t, y)] fun q => h k q.2 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
          (show R < ε k * (t, y).1 from ht2)] with q (hq : R < ε k * q.1)
        exact hg k q.1 q.2 hq
      have h7 : frameDeriv T.frame 0 (fun x => (g.1 x : ℂ)) (e.map (t, y)) = 0 := by
        rw [← e.isIdentification_plus.toIsIdentification.frameDeriv_comp hp 0
          (hgs.mdifferentiableAt (by simp)), frameDeriv, h6.mfderiv_eq]
        exact frameDeriv_cylinderFrame_zero_comp_snd (e := e.datum.metric.frame) (p := (t, y))
          ((hh k).1.mdifferentiableAt (by simp))
      have h8 (w : M → PairSpace) : e.time w t y = (w (e.map (t, y))).fst 0 :=
        congrArg (fun q : PairSpace => q.fst 0) (e.toPath_time_slice w (t, y))
      have h9 : e.time (turn g v₀) t y = (v₀ (e.map (t, y))).fst 0 -
          ((g.1 (e.map (t, y)) : ℂ)⁻¹ * frameDeriv T.frame 0 (fun x => (g.1 x : ℂ))
            (e.map (t, y))).im := h8 _
      rw [h9, h7, ← h8, h4]
      simp
    · refine (e.slice_gauge hgs hk).trans ?_
      rw [h5]
      exact (congrArg (gaugeField _ _ · _) (funext fun y => hg k t y ht2)).trans (hB k)

end FurtherProofs.MonopoleKnot
