/-
Disjoint half strips at the vertices of a region.
-/
import Canon.Lemmas.FurtherNotions.SuturedFloer.SubsurfaceCharts

/-!
# Disjoint half strips

At its vertices a region with corners consists of half strips.  Two of them are disjoint near the
end, or one of them contains the other there and the latter can be left out.  So the half strips can
be taken to be disjoint.

## Main result

* `FurtherNotions.HasCorners.exists_disjoint`: the disjoint half strips.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Topology Filter

noncomputable section

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] {P A B : Set S}

/-- Half strips in the region `P` with one side on the edges `A` and one on the edges `B`. -/
def IsHalfStrip (P A B : Set S) (v : unitInterval × ℝ≥0 → S) : Prop :=
  IsClosedEmbedding v ∧ range v ⊆ P ∧ v ⁻¹' A = {p | p.1 = 0} ∧ v ⁻¹' B = {p | p.1 = 1}

namespace IsHalfStrip

variable {v w : unitInterval × ℝ≥0 → S}

/-- The part of a half strip before a given height is compact. -/
theorem isCompact_head (hv : IsHalfStrip P A B v) (n : ℝ≥0) : IsCompact (v '' {p | p.2 ≤ n}) := by
  refine IsCompact.image ?_ hv.1.continuous
  have : {p : unitInterval × ℝ≥0 | p.2 ≤ n} = univ ×ˢ Iic n := by
    ext p
    simp
  rw [this]
  exact isCompact_univ.prod (Icc_bot (a := n) ▸ isCompact_Icc)

/-- A half strip runs out of every compact set. -/
theorem exists_forall_le (hv : IsHalfStrip P A B v) {C : Set S} (hC : IsCompact C) :
    ∃ n : ℝ≥0, ∀ p, v p ∈ C → p.2 ≤ n := by
  obtain ⟨n, hn⟩ := ((hv.1.isCompact_preimage hC).image continuous_snd).bddAbove
  exact ⟨n, fun p hp => hn ⟨p, hp, rfl⟩⟩

/-- The part of a half strip from a given height on is a half strip. -/
theorem tail (hv : IsHalfStrip P A B v) (n : ℝ≥0) :
    IsHalfStrip P A B fun p => v (p.1, p.2 + n) := by
  have hn : Isometry fun t : ℝ≥0 => t + n := .of_dist_eq fun a b => by simp [NNReal.dist_eq]
  refine ⟨hv.1.comp (IsClosedEmbedding.id.prodMap hn.isClosedEmbedding), ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hv.2.1 (mem_range_self _)
  · exact Set.ext fun p => Set.ext_iff.1 hv.2.2.1 (p.1, p.2 + n)
  · exact Set.ext fun p => Set.ext_iff.1 hv.2.2.2 (p.1, p.2 + n)

/-- Two half strips are disjoint from some height on, or the first contains the second from some
height on. -/
theorem exists_disjoint_or_subset [ChartedSpace ℂ S] (hP : IsSubsurface P)
    (hf : frontier P = A ∪ B) (hv : IsHalfStrip P A B v) (hw : IsHalfStrip P A B w) :
    ∃ n : ℝ≥0, Disjoint (v '' {p | n ≤ p.2}) (w '' {p | n ≤ p.2}) ∨
      w '' {p | n ≤ p.2} ⊆ range v := by
  obtain ⟨m, hm⟩ := hw.exists_forall_le (hv.isCompact_head 0)
  obtain ⟨O, hO, hOv⟩ := hP.isOpen_strip hf hv.1.continuous hv.1.injective hv.2.1 hv.2.2.1 hv.2.2.2
  have hOP (x : S) (hx : x ∈ P) : x ∈ O ↔ x ∈ v '' {p | 0 < p.2} := Set.ext_iff.1 hOv ⟨x, hx⟩
  have hJ : IsPreconnected (w '' {p | m + 1 ≤ p.2}) := by
    refine IsPreconnected.image ?_ w hw.1.continuous.continuousOn
    have : {p : unitInterval × ℝ≥0 | m + 1 ≤ p.2} = univ ×ˢ Ici (m + 1) := by
      ext p
      simp
    rw [this]
    exact isPreconnected_univ.prod isPreconnected_Ici
  have hJP : w '' {p | m + 1 ≤ p.2} ⊆ P := (image_subset_range _ _).trans hw.2.1
  refine ⟨m + 1, ((isPreconnected_iff_subset_of_disjoint.1 hJ) O (range v)ᶜ hO
    hv.1.isClosed_range.isOpen_compl ?_ ?_).symm.imp (fun h => ?_) fun h x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hx : w p ∈ range v
    · obtain ⟨q, hq⟩ := hx
      refine Or.inl ((hOP _ (hJP ⟨p, hp, rfl⟩)).2 ⟨q, (not_le.1 fun h0 => ?_ : 0 < q.2), hq⟩)
      exact absurd (hm p ⟨q, h0, hq⟩) (not_le.2 (lt_of_lt_of_le (lt_add_one m) hp))
    · exact Or.inr hx
  · rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    exact fun x hx hx' => hx'.2 (image_subset_range _ _ ((hOP x (hJP hx)).1 hx'.1))
  · exact disjoint_left.2 fun x hx hx' => h hx' (image_subset_range _ _ hx)
  · exact image_subset_range _ _ ((hOP x (hJP hx)).1 (h hx))

end IsHalfStrip

/-- **Disjoint half strips.**  A closed subsurface with corners consists of a compact part and of
finitely many disjoint half strips. -/
theorem HasCorners.exists_disjoint [ChartedSpace ℂ S] [T2Space S] (hP : IsSubsurface P)
    (hf : frontier P = A ∪ B) (h : HasCorners P A B) :
    ∃ V : Set (unitInterval × ℝ≥0 → S), V.Finite ∧ (∀ v ∈ V, IsHalfStrip P A B v) ∧
      V.PairwiseDisjoint range ∧ IsCompact (closure (P \ ⋃ v ∈ V, range v)) := by
  let F : Set (Set (unitInterval × ℝ≥0 → S)) := {V | V.Finite ∧ (∀ v ∈ V, IsHalfStrip P A B v) ∧
    IsCompact (closure (P \ ⋃ v ∈ V, range v))}
  obtain ⟨V, ⟨hV, hs, hc⟩, hmin⟩ := (measure Set.ncard).wf.has_min F h
  have hd : ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      ∃ n : ℝ≥0, Disjoint (v '' {p | n ≤ p.2}) (w '' {p | n ≤ p.2}) := fun v hv w hw hvw => by
    obtain ⟨n, hn | hn⟩ := (hs v hv).exists_disjoint_or_subset hP hf (hs w hw)
    · exact ⟨n, hn⟩
    · refine absurd (ncard_sdiff_singleton_lt_of_mem hw hV) (hmin (V \ {w}) ⟨hV.sdiff, ?_, ?_⟩)
      · exact fun u hu => hs u hu.1
      · refine (hc.union ((hs w hw).isCompact_head n)).of_isClosed_subset isClosed_closure
          (closure_minimal ?_ (isClosed_closure.union ((hs w hw).isCompact_head n).isClosed))
        rintro x ⟨hx, hxV⟩
        by_cases hxw : x ∈ ⋃ u ∈ V, range u
        · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hxw
          obtain rfl : u = w := of_not_not fun h => hxV (mem_biUnion ⟨hu, h⟩ hxu)
          obtain ⟨p, rfl⟩ := hxu
          have hp : p.2 ≤ n := not_lt.1 fun hp => hxV (mem_biUnion ⟨hv, hvw⟩ (hn ⟨p, hp.le, rfl⟩))
          exact Or.inr ⟨p, hp, rfl⟩
        · exact Or.inl (subset_closure ⟨hx, hxw⟩)
  obtain ⟨n, hn⟩ : ∃ n : ℝ≥0, ∀ v ∈ V, ∀ w ∈ V, v ≠ w →
      Disjoint (v '' {p | n ≤ p.2}) (w '' {p | n ≤ p.2}) := by
    refine Eventually.exists (f := atTop) ?_
    rw [eventually_all_finite hV]
    intro v hv
    rw [eventually_all_finite hV]
    intro w hw
    by_cases hvw : v = w
    · exact Eventually.of_forall fun _ h => absurd hvw h
    · obtain ⟨m, hm⟩ := hd v hv w hw hvw
      filter_upwards [eventually_ge_atTop m] with n hn _
      exact hm.mono (image_mono fun p hp => hn.trans hp) (image_mono fun p hp => hn.trans hp)
  let t (v : unitInterval × ℝ≥0 → S) (p : unitInterval × ℝ≥0) : S := v (p.1, p.2 + n)
  have ht (v : unitInterval × ℝ≥0 → S) : range (t v) ⊆ v '' {p | n ≤ p.2} := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(p.1, p.2 + n), (le_add_self : n ≤ p.2 + n), rfl⟩
  have hV' : IsCompact (⋃ v ∈ V, v '' {p | p.2 ≤ n}) :=
    hV.isCompact_biUnion fun v hv => (hs v hv).isCompact_head n
  refine ⟨t '' V, hV.image t, forall_mem_image.2 fun v hv => (hs v hv).tail n, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    exact (hn v hv w hw fun h => hvw (h ▸ rfl)).mono (ht v) (ht w)
  · refine (hc.union hV').of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_closure.union hV'.isClosed))
    rintro x ⟨hx, hxV⟩
    by_cases hxv : x ∈ ⋃ v ∈ V, range v
    · obtain ⟨v, hv, ⟨p, rfl⟩⟩ := mem_iUnion₂.1 hxv
      have hp : p.2 ≤ n := not_lt.1 fun hp => hxV (mem_biUnion ⟨v, hv, rfl⟩
        ⟨(p.1, p.2 - n), congrArg v (Prod.ext rfl (tsub_add_cancel_of_le hp.le))⟩)
      exact Or.inr (mem_biUnion hv ⟨p, hp, rfl⟩)
    · exact Or.inl (subset_closure ⟨hx, hxv⟩)

end FurtherNotions
