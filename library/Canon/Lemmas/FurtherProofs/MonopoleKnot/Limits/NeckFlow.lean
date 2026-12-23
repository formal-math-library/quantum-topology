/-
Monopoles on the necks of a four-manifold are trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TemporalGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice

/-!
# Monopoles on necks

On a neck a pair is a path of pairs on the slice, with a component of the connection in the
direction of the time.  A gauge transformation removes this component.  So solutions of the
Seiberg-Witten equations on a neck are trajectories, up to gauge transformations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_path_of_margin`: inside a neck, smooth
  pairs are restrictions of smooth paths.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_isFlowOn`: solutions are trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck)
  {v : M → PairSpace} (hv : S.pairs.IsSmooth v) {J : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
  (hJN : ∀ t ∈ J, Icc (t - δ) (t + δ) ⊆ N.times)
include hv hδ hJN

/-- Near times at a distance from the ends of a neck, a smooth pair is a smooth path. -/
theorem exists_path_of_margin :
    ∃ (c : ℝ → N.datum.Slice → ℝ) (z : ℝ → MonopoleFloer.Field N.datum.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        (fun p : ℝ × N.datum.Slice => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2)) ∧
      ∀ t ∈ J, ∀ᶠ s in 𝓝 t, c s = N.time v s ∧ z s = N.slice v s := by
  obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℝ) isClosed_closure ((Metric.closure_subset_thickening (half_pos hδ) J).trans
      (Metric.thickening_subset_interior_cthickening (δ / 2) J))
  refine ⟨fun s => χ s • N.time v s, fun s => χ s • N.slice v s, fun ⟨t, y⟩ => ?_, fun t ht => ?_⟩
  · by_cases ht : t ∈ Metric.cthickening (δ / 2) J
    · obtain ⟨s, hs, hst⟩ := Metric.mem_thickening_iff.1
        (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) J ht)
      rw [Real.dist_eq, abs_lt] at hst
      obtain ⟨c, z, hz, hcz⟩ := exists_path (t := t) hv (mem_of_superset
        (Icc_mem_nhds (by linarith) (by linarith)) (hJN s hs))
      have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N.datum.Slice => χ p.1 :=
        χ.contMDiff.comp contMDiff_fst
      refine ((h3.smul hz) (t, y)).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_fst (p := (t, y))).eventually hcz] with p hp
      exact Prod.ext (congrArg (χ p.1 * · p.2) hp.1.symm)
        (congrArg (fun x : MonopoleFloer.Field _ => χ p.1 • (x.1 p.2, x.2 p.2)) hp.2.symm)
    · refine contMDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_fst (p := (t, y))).preimage_mem_nhds
        (Metric.isClosed_cthickening.isOpen_compl.mem_nhds ht)] with p hp
      simp [h2 p.1 hp]
  · filter_upwards [(mem_nhdsSet_iff_forall.1 h1) t (subset_closure ht)] with s hs
    simp [show χ s = 1 from hs]

variable [BoundarylessManifold I M]

/-- **Monopoles on a neck are trajectories**: the transform of a trajectory under a gauge
transformation which depends on the time. -/
theorem exists_isFlowOn
    {p : ℝ → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hp : ∀ t, ∀ g ∈ gaugeGroup N.datum.Slice, ∀ x, IsSmoothField x →
      p t (gaugeField N.datum.isLocalFrameOn N.datum.field g x) =
        turnField N.datum.isLocalFrameOn N.datum.field g (p t x))
    (h : ∀ t ∈ J, ∀ y, S.equation v (N.map (t, y)) +
      N.datum.pathEquiv (0, fun t => p t (N.slice v t)) (t, y) = 0) :
    ∃ (θ : ℝ → N.datum.Slice → ℝ) (z : ℝ → MonopoleFloer.Field N.datum.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × N.datum.Slice => θ p.1 p.2) ∧
      IsFlowOn N.datum.isLocalFrameOn N.datum.field p J z ∧ ∀ t ∈ J,
        phaseTime θ t = (fun y => 2 * N.time v t y) ∧
        turnPath N.datum.isLocalFrameOn N.datum.field θ 1 z t = N.slice v t := by
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  obtain ⟨c, w, hcw, hev⟩ := exists_path_of_margin N hv hδ hJN
  have hws : IsSmoothFamily w := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hcw,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hcw⟩
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N.datum.Slice => c p.1 p.2 :=
    contDiff_fst.comp_contMDiff hcw
  obtain ⟨θ, z, hθ, hz, hθc, hθz⟩ := exists_isFlowOn_of_gaugeVelocity he hu h0 hp
    (c := fun t y => 2 * c t y) (contMDiff_const.mul hc) hws fun t ht => by
      have h1 (y : N.datum.Slice) : N.datum.pathEquiv (0, fun t => p t (N.slice v t)) (t, y) =
          N.datum.pathEquiv (0, fun s => p t (N.slice v s)) (t, y) := rfl
      simp only [gaugeVelocity, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
      rw [eq_neg_iff_add_eq_zero, add_right_comm]
      exact N.timeDeriv_add_gradient_add hv (hJN t ht ⟨by linarith, by linarith⟩)
        (fun y => h1 y ▸ h t ht y) hcw (hev t ht)
  refine ⟨θ, z, hθ, hz, fun t ht => ⟨funext fun y => ?_, ?_⟩⟩
  · simp only [hθc, (hev t ht).self_of_nhds.1]
  · rw [hθz, (hev t ht).self_of_nhds.2]

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot
