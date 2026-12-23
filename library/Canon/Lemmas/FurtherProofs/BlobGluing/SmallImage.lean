/-
Connected sets with small image under a map with finite fibres.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Basic

/-!
# Connected sets with a small image

If a continuous map on a compact metric space has finite fibres, then connected sets with a small
image are small.

## Main results

* `FurtherProofs.BlobGluing.exists_dist_lt_of_finite_fibres`
-/

open Metric Set

namespace FurtherProofs.BlobGluing

/-- **Connected sets with a small image are small**, for a continuous map with finite fibres on a
compact space. -/
theorem exists_dist_lt_of_finite_fibres {D X : Type*} [MetricSpace D] [CompactSpace D]
    [MetricSpace X] {q : D → X} (hq : Continuous q) (hfin : ∀ x, (q ⁻¹' {x}).Finite) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ K : Set D, IsPreconnected K →
      (∀ a ∈ K, ∀ b ∈ K, dist (q a) (q b) < δ) → ∀ a ∈ K, ∀ b ∈ K, dist a b < ε := by
  have h : ∀ x : X, ∃ δ > 0, ∀ K : Set D, IsPreconnected K → q '' K ⊆ ball x δ →
      ∀ a ∈ K, ∀ b ∈ K, dist a b < ε := fun x => by
    obtain ⟨U, hU, hdisj⟩ := (hfin x).t2_separation
    let V : D → Set D := fun a => U a ∩ ball a (ε / 2)
    have hV : ∀ a, IsOpen (V a) := fun a => (hU a).2.inter isOpen_ball
    have hC : IsClosed (q '' (⋃ a ∈ q ⁻¹' {x}, V a)ᶜ) :=
      ((isClosed_compl_iff.2 (isOpen_biUnion fun a _ => hV a)).isCompact.image hq).isClosed
    have hx : x ∉ q '' (⋃ a ∈ q ⁻¹' {x}, V a)ᶜ := by
      rintro ⟨a, ha, rfl⟩
      exact ha (mem_biUnion rfl ⟨(hU a).1, mem_ball_self (half_pos hε)⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isOpen_compl x hx
    refine ⟨δ, hδ, fun K hK hqK a ha b hb => ?_⟩
    have hcov : K ⊆ ⋃ a ∈ q ⁻¹' {x}, V a := fun c hc => by
      by_contra h
      exact hball (hqK (mem_image_of_mem q hc)) ⟨c, h, rfl⟩
    obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 (hcov ha)
    have hKc : K ⊆ V c := by
      refine hK.subset_left_of_subset_union (hV c)
        (isOpen_biUnion (s := q ⁻¹' {x} \ {c}) fun a _ => hV a) ?_ (fun a ha => ?_) ⟨a, ha, hac⟩
      · exact disjoint_iUnion₂_right.2 fun d hd =>
          (hdisj hc hd.1 (Ne.symm hd.2)).mono inter_subset_left inter_subset_left
      · obtain ⟨d, hd, had⟩ := mem_iUnion₂.1 (hcov ha)
        by_cases h : d = c
        · exact Or.inl (h ▸ had)
        · exact Or.inr (mem_iUnion₂.2 ⟨d, ⟨hd, h⟩, had⟩)
    calc dist a b ≤ dist a c + dist b c := dist_triangle_right a b c
      _ < ε / 2 + ε / 2 := add_lt_add hac.2 (hKc hb).2
      _ = ε := add_halves ε
  choose δ hδ hK using h
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_range hq)
    (fun x => isOpen_ball (x := x) (ε := δ x)) fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (hδ x)⟩
  refine ⟨η, hη, fun K hKc hdist a ha b hb => ?_⟩
  obtain ⟨x, hx⟩ := hleb (q a) (mem_range_self a)
  refine hK x K hKc ?_ a ha b hb
  rintro _ ⟨c, hc, rfl⟩
  exact hx (hdist c hc a ha)

end FurtherProofs.BlobGluing
