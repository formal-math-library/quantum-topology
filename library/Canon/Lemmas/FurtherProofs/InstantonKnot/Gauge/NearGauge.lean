/-
Gauge transformations which are close to each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Gauge transformations near each other

Over a compact manifold countably many gauge transformations are near all others, and two gauge
transformations which are near each other are joined by one over the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_countable_near`
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_join`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}

/-- **Countably many gauge transformations are near all.** -/
theorem exists_countable_near [FiniteDimensional ℝ E] [CompactSpace N] [T2Space N]
    (F : QuaternionBundle T) (G : Set (N → ℍ[ℝ])) (hG : ∀ g ∈ G, g ∈ F.gaugeGroup) :
    ∃ G' ⊆ G, G'.Countable ∧ ∀ g ∈ G, ∃ h ∈ G', ∀ x, ‖g x - h x‖ < 1 := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have h1 (x : N) : ∃ K ∈ 𝓝 x, K ⊆ T.source (T.index x) ∧ IsCompact K :=
    local_compact_nhds ((T.isOpen_source _).mem_nhds (T.mem_source_index x))
  choose K hx hs hK using h1
  obtain ⟨s, hu⟩ := CompactSpace.elim_nhds_subcover K hx
  have (x : N) : CompactSpace (K x) := isCompact_iff_compactSpace.1 (hK x)
  let Φ (g : G) (x : s) : C(K x, ℍ[ℝ]) := ⟨fun y => F.read (T.index x) g y,
    ((hG g g.2).1 _).continuousOn.mono (hs x) |>.domRestrict⟩
  obtain ⟨t, ht, hc, hd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range Φ)).exists_countable_dense_subset
  obtain ⟨u, rfl, hi⟩ := exists_image_eq_injOn_of_subset_range ht
  refine ⟨(↑) '' u, by simp, (countable_of_injective_of_countable_image hi hc).image _,
    fun g hg => ?_⟩
  obtain ⟨_, ⟨h, hh, rfl⟩, hgh⟩ := Metric.mem_closure_iff.1 (hd ⟨⟨g, hg⟩, rfl⟩) 1 one_pos
  refine ⟨h, ⟨h, hh, rfl⟩, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ s, x ∈ K y := by simpa using hu.ge (mem_univ x)
  have h2 := (ContinuousMap.dist_apply_le_dist (⟨x, hxy⟩ : K y)).trans_lt
    ((dist_le_pi_dist _ _ (⟨y, hy⟩ : s)).trans_lt hgh)
  rw [dist_eq_norm] at h2
  simpa [Φ, MetricBundle.read, ← map_sub] using h2

/-- **Gauge transformations near each other are joined over the cylinder.** -/
theorem exists_join {F : QuaternionBundle T} {g h : N → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup)
    (hh : h ∈ F.gaugeGroup) (hgh : ∀ x, ‖g x - h x‖ < 1) :
    ∃ u ∈ F.cylinder.gaugeGroup, (∀ t ≤ 0, ∀ x, u (t, x) = 1) ∧
      ∀ t ≥ 1, ∀ x, u (t, x) = (g x)⁻¹ * h x := by
  obtain ⟨v, hv⟩ : ∃ v : N → ℍ[ℝ], v = fun x => (g x)⁻¹ * h x := ⟨_, rfl⟩
  have h1 : v ∈ F.gaugeGroup := hv ▸ mul_mem (inv_mem_gaugeGroup hg) hh
  have h2 (x : N) : ‖v x - 1‖ < 1 := by
    have h3 : v x - 1 = -((g x)⁻¹ * (g x - h x)) := by
      simp [hv, mul_sub, ne_zero_of_mem_gaugeGroup hg x]
    simpa [h3, hg.2 x] using hgh x
  obtain ⟨w, hw⟩ : ∃ w : ℝ × N → ℍ[ℝ], w = fun p => 1 + Real.smoothTransition p.1 • (v p.2 - 1) :=
    ⟨_, rfl⟩
  have h4 (p : ℝ × N) : w p ≠ 0 := by
    intro h5
    have h6 : Real.smoothTransition p.1 • (v p.2 - 1) = -1 := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h5, hw]
    have h7 := congrArg norm h6
    rw [norm_smul, norm_neg, norm_one, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)] at h7
    nlinarith [h2 p.2, Real.smoothTransition.le_one p.1, Real.smoothTransition.nonneg p.1,
      norm_nonneg (v p.2 - 1)]
  have h5 : F.cylinder.IsSmooth w := by
    have h6 : F.cylinder.IsSmooth fun p => v p.2 :=
      fun k => (h1.1 k).comp contMDiff_snd.contMDiffOn fun _ hp => hp
    rw [hw]
    exact isSmooth_one.add ((h6.sub isSmooth_one).smul
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst))
  refine ⟨fun p => ‖w p‖⁻¹ • w p, ⟨h5.smul ?_, fun p => ?_⟩, fun t ht x => ?_, fun t ht x => ?_⟩
  · have h6 : (fun p => ‖w p‖⁻¹) = fun p => (√⟪w p, w p⟫)⁻¹ :=
      funext fun p => by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [h6]
    exact fun p => ContDiffAt.comp_contMDiffAt (g := fun r : ℝ => (√r)⁻¹)
      ((Real.contDiffAt_sqrt (inner_self_ne_zero.2 (h4 p))).inv (by simpa using h4 p))
        (h5.contMDiff_inner h5 p)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h4 p))]
  · simp [hw, Real.smoothTransition.zero_of_nonpos ht]
  · have h6 : w (t, x) = v x := by simp [hw, Real.smoothTransition.one_of_one_le ht]
    beta_reduce
    rw [h6, h1.2 x, inv_one, one_smul, hv]

end FurtherProofs.InstantonKnot.QuaternionBundle
