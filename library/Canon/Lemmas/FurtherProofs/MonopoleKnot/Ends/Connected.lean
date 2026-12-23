/-
The part of a four-manifold with cylindrical ends before a given time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# The part before a given time

A connected four-manifold with cylindrical ends stays connected if the ends are cut off.

## Main result

* `FurtherProofs.MonopoleKnot.isPreconnected_interior_time_le`
-/

open Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {Φ : κ → S.End} {τ : M → ℝ}

/-- **The part before a given time** of a connected manifold is connected. -/
theorem isPreconnected_interior_time_le (hΦ : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    [ConnectedSpace M] {s : ℝ} (hs : 0 < s) : IsPreconnected (interior {x | τ x ≤ s}) := by
  have hτ := hΦ.contMDiff.continuous
  have h1 : interior {x | τ x ≤ s} = {x | τ x < s} := by
    refine subset_antisymm (fun x hx => ?_)
      (interior_maximal (fun x (hx : τ x < s) => hx.le) (isOpen_lt hτ continuous_const))
    have h1 : τ x ≤ s := interior_subset (s := {x | τ x ≤ s}) hx
    refine h1.lt_of_ne fun h => ?_
    obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := hΦ.exists_map_eq (hs.trans_eq h.symm)
    have h2 : ContinuousAt (fun t => (t, y)) t := (Continuous.prodMk_left y).continuousAt
    have h3 : IsLocalMax (fun t => (Φ k).sign * t) t := by
      filter_upwards [(ContinuousAt.comp (f := fun t => (t, y)) ((Φ k).map.continuousAt hp)
        h2).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hx),
        h2.preimage_mem_nhds ((Φ k).map.open_source.mem_nhds hp)] with t' h4 h5
      exact (hΦ.apply_map k (t', y) h5).symm.trans_le
        (le_of_le_of_eq h4 (h.symm.trans (hΦ.apply_map k (t, y) hp)))
    have h4 := h3.hasDerivAt_eq_zero ((hasDerivAt_id t).const_mul _)
    rw [mul_one] at h4
    simpa [h4] using (Φ k).sign_mul_self
  rw [h1, isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv h0
  -- the part of an end before the time is connected
  have h2 (k : κ) : (Φ k).map.target ∩ {x | τ x < s} ⊆ u ∨
      (Φ k).map.target ∩ {x | τ x < s} ⊆ v := by
    refine isPreconnected_iff_subset_of_disjoint.1 ?_ u v hu hv (inter_subset_right.trans huv)
      (subset_empty_iff.1 (h0 ▸ inter_subset_inter_left _ inter_subset_right))
    have h3 : IsPreconnected ({t | (Φ k).sign * t ∈ Ioo 0 s} ×ˢ (univ : Set (Φ k).datum.Slice)) :=
      ((convex_Ioo 0 s).linear_preimage (LinearMap.mulLeft ℝ (Φ k).sign)).isPreconnected.prod
        isPreconnected_univ
    have h4 (p : ℝ × (Φ k).datum.Slice) : p ∈ (Φ k).map.source ↔ 0 < (Φ k).sign * p.1 :=
      (Φ k).toMetricEnd.mem_source_map p
    convert h3.image _ ((Φ k).map.continuousOn.mono fun p hp => (h4 p).2 hp.1.1) using 1
    refine subset_antisymm (fun x hx => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := (Φ k).map.image_source_eq_target.ge hx.1
      exact ⟨p, ⟨⟨(h4 p).1 hp, (hΦ.apply_map k p hp).symm.trans_lt hx.2⟩, mem_univ _⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have h5 := (h4 p).2 hp.1.1
      exact ⟨(Φ k).map.map_source h5, (hΦ.apply_map k p h5).trans_lt hp.1.2⟩
  have h3 {k k' : κ} {x : M} (hx : x ∈ (Φ k).map.target) (hx' : x ∈ (Φ k').map.target) : k = k' :=
    by_contra fun hne => disjoint_left.1 (hΦ.disjoint hne) hx hx'
  -- the whole manifold is covered by two open sets
  let K : Set κ := {k | (Φ k).map.target ∩ {x | τ x < s} ⊆ u}
  have h4 (w : Set M) (hw : IsOpen w) (K : Set κ) :
      IsOpen ({x | τ x < s} ∩ w ∪ ⋃ k ∈ K, (Φ k).map.target) :=
    ((isOpen_lt hτ continuous_const).inter hw).union
      (isOpen_biUnion fun k _ => (Φ k).map.open_target)
  have h5 (w : Set M) (K : Set κ) (hK : ∀ k ∈ K, (Φ k).map.target ∩ {x | τ x < s} ⊆ w)
      (h : univ ⊆ {x | τ x < s} ∩ w ∪ ⋃ k ∈ K, (Φ k).map.target) : {x | τ x < s} ⊆ w := by
    intro x hx
    obtain h | h := h (mem_univ x)
    · exact h.2
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 h
      exact hK k hk ⟨hxk, hx⟩
  refine (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _ (h4 u hu K) (h4 v hv Kᶜ)
    (fun x _ => ?_) ?_).imp (h5 u K fun k hk => hk) (h5 v Kᶜ fun k hk => (h2 k).resolve_left hk)
  · by_cases hx : τ x < s
    · exact (huv hx).imp (fun h => Or.inl ⟨hx, h⟩) fun h => Or.inl ⟨hx, h⟩
    · obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (hs.trans_le (not_lt.1 hx))
      have h6 := (Φ k).map.map_source hp
      by_cases hk : k ∈ K
      exacts [Or.inl (Or.inr (mem_biUnion hk h6)), Or.inr (Or.inr (mem_biUnion hk h6))]
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have h6 (hx : τ x < s) (hu : x ∈ u) (hv : x ∈ v) : False := by
      have h7 : x ∈ {x | τ x < s} ∩ (u ∩ v) := ⟨hx, hu, hv⟩
      rwa [h0] at h7
    obtain ⟨-, ⟨hx, hu⟩ | hu, ⟨hx', hv⟩ | hv⟩ := hx
    · exact h6 hx hu hv
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hv
      exact h6 hx hu ((h2 k).resolve_left hk ⟨hxk, hx⟩)
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hu
      exact h6 hx' (hk ⟨hxk, hx'⟩) hv
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hu
      obtain ⟨k', hk', hxk'⟩ := mem_iUnion₂.1 hv
      exact hk' (h3 hxk hxk' ▸ hk)

end FurtherProofs.MonopoleKnot
