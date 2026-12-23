import Canon.Lemmas.FurtherProofs.BlobAction.RegionSqueezes
import Canon.Lemmas.FurtherProofs.BlobAction.SmallRegions
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.FieldLevels

/-!
# Enlarging regions along levels

Let the region `w` lie in the region `v`, and let `f` be a piecewise-linear function on a blob `T`
of `v`.  The part of `T` below a generic level that `w` does not meet can be added to `w`.

## Main definitions

* `PLBlob.Region.IsEnlarged w E e`: the region `e` is obtained from `w` by adding the blob `E`.

## Main results

* `PLBlob.Region.exists_isMeagre_isEnlarged`
-/

open Set PLBlob
open scoped Manifold

namespace PLBlob.Region

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {w v : Region S X} {T : Blob X}

open scoped Classical in
/-- The region `e` is obtained from `w` by adding the blob `E`. -/
def IsEnlarged (w : Region S X) (E : Blob X) (e : Region S X) : Prop :=
  e.blobs = insert E (w.blobs.filter (¬· ≤ E)) ∧ e.field = w.field

/-- **Enlarging a region.**  Let `w` lie in `v`, and let `f` be a piecewise-linear function on a
blob `T` of `v`.  For all levels `t` outside a meagre set that `w` does not meet, the part of `T`
below `t` can be added to `w`, and the resulting region lies in `v`. -/
theorem exists_isMeagre_isEnlarged (h : w ≤ v) (hT : T ∈ v.blobs) {f : T.ball → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) : ∃ N : Set ℝ, IsMeagre N ∧ ∀ t ∉ N, t ∈ range f →
      (∀ y, T.map y ∈ w.space → f y ≠ t) → ∀ E, T.IsPreimage f (Iic t) E →
        (∃ e, w.IsEnlarged E e ∧ w ≤ e ∧ e.IsFilledBelow T f t) ∧
          ∀ e, w.IsEnlarged E e → e ≤ v := by
  classical
  obtain ⟨N, hN, h₁⟩ := PLTopology.exists_isMeagre_isCut_insert S h.2.1
    (Finset.mem_union_right _ hT) hf
  -- the blobs of `w` inside `T`
  have h₂ : ∀ b : Blob X, ∃ N : Set ℝ, N.Finite ∧ (b ≤ T → ∃ s : b.ball → T.ball, IsPart s ∧
      T.map ∘ s = b.map ∧ ∀ t ∉ N, (∀ y, f (s y) ≤ t) → ∀ E, T.IsPreimage f (Iic t) E → b ≤ E) :=
    fun b => by
      by_cases hb : b ≤ T
      · obtain ⟨s, hs, hsb⟩ := id hb
        obtain ⟨N, hN, h⟩ := PLTopology.exists_finite_isPart_lift hs hf
        refine ⟨N, hN, fun _ => ⟨s, hs, hsb, fun t ht hst E ⟨i, hi, _, hiE⟩ => ?_⟩⟩
        obtain ⟨q, hq, hqs⟩ := h t ht hst _ i hi
        exact ⟨q, hq, by rw [← hiE, ← hsb, ← hqs]; rfl⟩
      · exact ⟨∅, finite_empty, fun h => absurd h hb⟩
  choose N' hN' h₂ using h₂
  refine ⟨N ∪ ⋃ b ∈ w.blobs, N' b, hN.union (Finite.isMeagre (w.blobs.finite_toSet.biUnion
    fun b _ => hN' b)), fun t ht ⟨y₀, hy₀⟩ hw E hE => ?_⟩
  have hside : ∀ b ∈ w.blobs, ∀ s : b.ball → T.ball, IsPart s → T.map ∘ s = b.map →
      (∀ y, f (s y) ≤ t) ∨ ∀ y, t ≤ f (s y) := fun b hb s hs hsb => by
    have hst : ∀ y, f (s y) ≠ t := fun y =>
      hw _ (range_subset_space hb ⟨y, (congrFun hsb y).symm⟩)
    by_contra! hc
    obtain ⟨⟨y, hy⟩, z, hz⟩ := hc
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (hf.1.comp hs.isPL.continuous)
      ⟨z, hz.le⟩ ⟨y, hy.le⟩
    exact hst x hx
  obtain ⟨i, hi, hip, hiE⟩ := id hE
  have hQ : S.IsCut (insert E (w.blobs ∪ v.blobs)) w.field := by
    refine h₁ t (fun h => ht (.inl h)) E i hi hiE _ fun b hb =>
      (Finset.mem_insert.1 hb).imp_right fun hb => ⟨hb, fun hbT => ?_⟩
    rcases Finset.mem_union.1 hb with hb | hb
    exacts [hside b hb, absurd (v.isAntichain.eq hb hT hbT.le) hbT.ne]
  have hEw : ∀ b ∈ w.blobs, ¬E ≤ b := fun b hb ⟨r, _, hr⟩ => by
    obtain ⟨y, rfl⟩ := hi.range_eq.superset hy₀.le
    exact hw (i y) (range_subset_space hb ⟨r y, (congrFun (hr.trans hiE.symm) y)⟩) hy₀
  have hanti : IsAntichain (· ≤ ·) (insert E (w.blobs.filter (¬· ≤ E)) : Set (Blob X)) :=
    (w.isAntichain.subset fun b hb => (Finset.mem_filter.1 hb).1).insert
      (fun b hb _ => (Finset.mem_filter.1 hb).2) fun b hb _ => hEw b (Finset.mem_filter.1 hb).1
  have hblobs : insert E (w.blobs.filter (¬· ≤ E)) ⊆ insert E (w.blobs ∪ v.blobs) :=
    Finset.insert_subset_insert E fun b hb => Finset.mem_union_left _ (Finset.mem_filter.1 hb).1
  refine ⟨⟨⟨insert E (w.blobs.filter (¬· ≤ E)), (Finset.coe_insert E _).symm ▸ hanti, w.field,
    hQ.mono hblobs⟩, ⟨rfl, rfl⟩, ⟨fun b hb => ?_, hQ.mono ?_, .refl⟩,
      ⟨E, Finset.mem_insert_self _ _, hE, fun c hc hcT hcE => ?_⟩⟩, fun e ⟨heb, hef⟩ =>
      ⟨fun b hb => ?_, ?_, hef ▸ h.2.2⟩⟩
  · by_cases hbE : b ≤ E
    exacts [⟨E, Finset.mem_insert_self _ _, hbE⟩,
      ⟨b, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hb, hbE⟩), le_rfl⟩]
  · exact Finset.union_subset (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hblobs
  · obtain ⟨hc, hcE⟩ := Finset.mem_filter.1 ((Finset.mem_insert.1 hc).resolve_left hcE)
    obtain ⟨s, hs, hsc, h⟩ := h₂ c hcT
    exact ⟨s, hs, hsc, (hside c hc s hs hsc).resolve_left fun hst =>
      hcE (h t (fun h => ht (.inr (mem_biUnion hc h))) hst E hE)⟩
  · rcases Finset.mem_insert.1 (heb ▸ hb) with rfl | hb
    exacts [⟨T, hT, ⟨i, hip, hiE⟩⟩, h.1 b (Finset.mem_filter.1 hb).1]
  · rw [heb, hef]
    exact hQ.mono (Finset.union_subset hblobs
      (Finset.subset_union_right.trans (Finset.subset_insert _ _)))

end PLBlob.Region
