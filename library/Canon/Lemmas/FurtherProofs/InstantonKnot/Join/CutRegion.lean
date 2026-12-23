/-
The parts of a space which is cut along necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Region

/-!
# The parts of a space with necks

A space with ends is cut along the middles of necks.  The ends of a part are those of the space
which lie there, and the halves of the necks.

## Main result

* `FurtherProofs.InstantonKnot.Join.IsCut.isRegion`: a part with its ends.
-/

open scoped Topology
open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {M : Type*} [TopologicalSpace M] {ι₁ ι₂ κ₁ κ₂ η η' : Type*} {N : ι₁ ⊕ η' → Type*}
  {N' : κ₁ ⊕ η → Type*} {P : ι₂ → Type*} {P' : κ₂ → Type*} [∀ i, TopologicalSpace (N i)]
  [∀ k, TopologicalSpace (N' k)] [∀ i, TopologicalSpace (P i)] [∀ k, TopologicalSpace (P' k)]

/-- **A part of a space with necks** has the ends `e` and `e'` of the space, and the halves of the
necks.  The other ends `d` and `d'` of the space lie in the other part. -/
theorem IsCut.isRegion [T2Space M] [∀ k, CompactSpace (N (.inr k))]
    [∀ k, CompactSpace (N' (.inr k))] {c : ∀ k, OpenPartialHomeomorph (ℝ × N' (.inr k)) M}
    {c' : ∀ k, OpenPartialHomeomorph (ℝ × N (.inr k)) M} {U V : Set M} (h : IsCut c c' U V)
    {e : ∀ i, OpenPartialHomeomorph (ℝ × N i) M} {e' : ∀ k, OpenPartialHomeomorph (ℝ × N' k) M}
    {d : ∀ i, OpenPartialHomeomorph (ℝ × P i) M} {d' : ∀ k, OpenPartialHomeomorph (ℝ × P' k) M}
    (he : ∀ k, e (.inr k) = earlyEnd (c' k)) (he' : ∀ k, e' (.inr k) = lateEnd (c k))
    (hs : ∀ i, (e (.inl i)).source = {p | p.1 < 0})
    (hs' : ∀ k, (e' (.inl k)).source = {p | 0 < p.1})
    (ht : ∀ i, (d i).source = {p | p.1 < 0}) (ht' : ∀ k, (d' k).source = {p | 0 < p.1})
    (hU : ∀ i, (e (.inl i)).target ⊆ U) (hU' : ∀ k, (e' (.inl k)).target ⊆ U)
    (hV : ∀ i, (d i).target ⊆ V) (hV' : ∀ k, (d' k).target ⊆ V)
    (hcl : ∀ i, IsClosed (e (.inl i) '' {p | p.1 ≤ -1}))
    (hcl' : ∀ k, IsClosed (e' (.inl k) '' {p | 1 ≤ p.1}))
    (hd : Pairwise (onFun Disjoint (Sum.elim
      (Sum.elim (fun i => (e (.inl i)).target) fun k => (c' k).target)
      (Sum.elim (fun k => (e' (.inl k)).target) fun k => (c k).target))))
    (hc : ∀ r, 0 ≤ r → IsCompact
      (((⋃ i, e (.inl i) '' {p | p.1 < -r}) ∪ ⋃ i, d i '' {p | p.1 < -r}) ∪
        ((⋃ k, e' (.inl k) '' {p | r < p.1}) ∪ ⋃ k, d' k '' {p | r < p.1}))ᶜ) :
    IsRegion U e e' where
  isOpen := h.isOpen_left
  source_incoming := Sum.rec hs fun k => he k ▸ source_earlyEnd (h.source_eq' k)
  source_outgoing := Sum.rec hs' fun k => he' k ▸ source_lateEnd (h.source_eq k)
  target_incoming := Sum.rec hU fun k x hx => by
    rw [he] at hx
    obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_earlyEnd (h.source_eq' k)).1 hx
    exact h.mem_left' k t y h1 h2
  target_outgoing := Sum.rec hU' fun k x hx => by
    rw [he'] at hx
    obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_lateEnd (h.source_eq k)).1 hx
    exact h.mem_left k t y h1 h2
  isClosed_incoming := Sum.rec (fun i => (hcl i).preimage continuous_subtype_val)
    fun k => he k ▸ h.isClosed_early k
  isClosed_outgoing := Sum.rec (fun k => (hcl' k).preimage continuous_subtype_val)
    fun k => he' k ▸ h.isClosed_late k
  disjoint := by
    have h1 (i : (ι₁ ⊕ η') ⊕ (κ₁ ⊕ η)) :
        Sum.elim (fun i => (e i).target) (fun k => (e' k).target) i ⊆
          Sum.elim (Sum.elim (fun i => (e (.inl i)).target) fun k => (c' k).target)
            (Sum.elim (fun k => (e' (.inl k)).target) fun k => (c k).target) i := by
      rcases i with (i | i) | (i | i)
      · exact subset_rfl
      · exact (he i ▸ inter_subset_left : (e (.inr i)).target ⊆ (c' i).target)
      · exact subset_rfl
      · exact (he' i ▸ inter_subset_left : (e' (.inr i)).target ⊆ (c i).target)
    exact fun i j hij => (hd hij).mono (h1 i) (h1 j)
  isCompact r hr := by
    have h1 {x : M} (hx : x ∈ U) (i : ι₂) : x ∉ d i '' {p | p.1 < -r} := fun ⟨p, hp, h2⟩ =>
      disjoint_left.1 h.disjoint hx (hV i (h2 ▸ (d i).map_source
        (ht i ▸ (show p.1 < -r from hp).trans_le (neg_nonpos.2 hr))))
    have h2 {x : M} (hx : x ∈ U) (k : κ₂) : x ∉ d' k '' {p | r < p.1} := fun ⟨p, hp, h2⟩ =>
      disjoint_left.1 h.disjoint hx (hV' k (h2 ▸ (d' k).map_source (ht' k ▸ hr.trans_lt hp)))
    convert h.isCompact (hc r hr) hr using 1
    ext x
    by_cases hx : x ∈ U
    · simp only [iUnion_sum, he, he', mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union,
        mem_iUnion, h1 hx, h2 hx, hx, exists_false, or_false, true_and, and_true, not_or]
      tauto
    · simp only [mem_sdiff, mem_inter_iff, hx, false_and, and_false]

end FurtherProofs.InstantonKnot.Join
