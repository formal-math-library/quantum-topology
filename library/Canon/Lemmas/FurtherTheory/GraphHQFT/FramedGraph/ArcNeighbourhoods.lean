/-
Neighbourhoods of the arcs of a framed graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.ArcSpine
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.OfNeighbourhoods

/-!
# Thickening framed graphs in standard position

Near its middle line the box of an arc is embedded, is disjoint from the boxes of the other arcs and
meets the boxes of the coupons only in the attached ends.  So the boxes of the arcs can be squeezed
to those of a thickened graph.

## Main result

* `FurtherTheory.GraphHQFT.FramedGraph.IsThickNormal.exists_thickens`: framed graphs in standard
  position can be thickened.
-/

open Set Filter Topology RibbonGraphB
open FurtherTheorems.GraphHQFT (IsThickOn box_subset_within exists_isThickOn_of_nhds)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

theorem isCompact_spine (A : Set Bool) : IsCompact (spine A) :=
  (isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)).union
    (A.toFinite.isCompact_biUnion fun _ _ =>
      isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc))

namespace FramedGraph

variable {Ω : FramedGraph W ι κ} {F : κ → ℝ × ℝ × ℝ → W.W} {legs : κ → Bool → List (ι × Bool)}
  {r : ι} {T : ℝ × ℝ × ℝ → W.W} {p : ℝ × ℝ × ℝ}

theorem IsArcBox.continuousWithinAt (hT : Ω.IsArcBox F legs r T)
    (hp : p ∈ spine (freeEnds legs r)ᶜ) : ContinuousWithinAt T (within (freeEnds legs r)) p := by
  obtain ⟨U, hU, h, -⟩ := hT.exists_isThickOn p hp
  exact (continuousWithinAt_inter hU).1 (inter_comm _ U ▸
    h.continuousOn p ⟨mem_of_mem_nhds hU, box_subset_within _ (spine_subset_box hp)⟩)

/-- A point of the middle line on a coupon is an attached end. -/
theorem IsArcBox.exists_level (h : Ω.IsThickNormal F legs) (hT : Ω.IsArcBox F legs r T) {c : κ}
    (hp : p ∈ spine (freeEnds legs r)ᶜ) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (he : T p = F c q) :
    ∃ e top, (r, e) ∈ legs c top ∧ p.2.1 = level e := by
  rcases hp with hp | hp
  · obtain ⟨s, t, z⟩ := p
    obtain ⟨rfl, ht, rfl⟩ := hp
    rw [hT.apply_line t ht] at he
    obtain ⟨e, top, hr, h1⟩ :=
      h.arc_mem r (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ c q hq he
    exact ⟨e, top, hr, by simpa using h1⟩
  · obtain ⟨e, hre, hs, ht, hz⟩ := mem_iUnion₂.1 hp
    obtain ⟨c', top, i, hi, h1⟩ := hT.exists_apply_eq_joint hre
    obtain rfl : c = c' := by_contra fun hc => (h.disjoint c c' hc).ne_of_mem
      (mem_image_of_mem _ hq) (mem_image_of_mem _ (RibbonGraph.joint_mem i e top hs hz))
      (he.symm.trans (h1 p ht))
    exact ⟨e, top, hi ▸ List.get_mem _ _, ht⟩

/-- Near the middle line the box of an arc meets that of a coupon only in attached ends. -/
theorem IsArcBox.eventually_level (h : Ω.IsThickNormal F legs) (hT : Ω.IsArcBox F legs r T) (c : κ)
    (hp : p ∈ spine (freeEnds legs r)ᶜ) : ∀ᶠ p in 𝓝 p, p ∈ box → ∀ q ∈ box, T p = F c q →
      ∃ e top, (r, e) ∈ legs c top ∧ p.2.1 = level e := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  suffices ∀ᶠ p in 𝓝 p, ∀ q ∈ box, q ∈ box → p ∈ box → T p = F c q →
      ∃ e top, (r, e) ∈ legs c top ∧ p.2.1 = level e by
    exact this.mono fun p hp hpb q hq => hp q hq hq hpb
  refine hb.eventually_forall_of_forall_eventually fun q hq => ?_
  by_cases he : T p = F c q
  · obtain ⟨e, top, hr, hl⟩ := hT.exists_level h hp hq he
    obtain ⟨i, hi⟩ := List.get_of_mem hr
    obtain ⟨δ, hδ, h1⟩ := hT.eq_coupon c top i e hi
    obtain ⟨U, hU, hbU, -, hUi, -⟩ := h.isThick c
    have hJ : Continuous fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
        joint (legs c top).length i e top x.1.1 (x.1.2.1 - level e) x.1.2.2 := by
      unfold joint FieldTheoryResults.SurgeryHQFT.portPlace
      split_ifs <;> fun_prop
    have hpb := spine_subset_box hp
    have h2 : ∀ᶠ x : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (p, q),
        joint (legs c top).length i e top x.1.1 (x.1.2.1 - level e) x.1.2.2 ∈ U :=
      hJ.continuousAt.preimage_mem_nhds (hU.mem_nhds (hbU (by
        simpa [hl] using RibbonGraph.joint_mem i e top hpb.1 hpb.2.2)))
    have h3 : ∀ᶠ x : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (p, q), |x.1.2.1 - level e| < δ :=
      (by fun_prop : Continuous fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
        |x.1.2.1 - level e|).continuousAt.eventually_lt_const (by simpa [hl] using hδ)
    filter_upwards [h2, h3] with x h2 h3 hxq hxp hx
    rw [h1 _ h3] at hx
    have h4 := hUi ⟨h2, by simp [within]⟩ ⟨hbU hxq, by simp [within]⟩ hx
    obtain ⟨h5, h6⟩ : (joint (legs c top).length i e top x.1.1 (x.1.2.1 - level e) x.1.2.2).2.1 ∈
      Icc (0 : ℝ) 1 := h4 ▸ hxq.2.1
    obtain ⟨-, ⟨h7, h8⟩, -⟩ := hxp
    refine ⟨e, top, hr, ?_⟩
    cases e <;> cases top <;> simp [joint, level] at h5 h6 ⊢ <;> linarith
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation he
    have h1 : ∀ᶠ x : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (p, q),
        x.1 ∈ within (freeEnds legs r) → T x.1 ∈ U :=
      (continuous_fst.tendsto (p, q)).eventually (eventually_nhdsWithin_iff.1
        ((hT.continuousWithinAt hp).eventually (hU.mem_nhds hpU)))
    have h2 : ∀ᶠ x : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ in 𝓝 (p, q), F c x.2 ∈ V :=
      (continuous_snd.tendsto (p, q)).eventually
        ((h.hasBoxes.contMDiff c).continuous.continuousAt.eventually (hV.mem_nhds hqV))
    filter_upwards [h1, h2] with x h1 h2 _ hxp hx
    exact (hUV.ne_of_mem (h1 (box_subset_within _ hxp)) h2 hx).elim

/-- A framed graph in standard position with boxes around its coupons can be thickened. -/
theorem IsThickNormal.exists_thickens [Finite ι] [Finite κ] (h : Ω.IsThickNormal F legs) :
    ∃ Γ : RibbonGraph W, Γ.Thickens Ω := by
  choose T hT using h.exists_isArcBox
  have hKF : ∀ r, spine (freeEnds legs r)ᶜ ⊆ within (freeEnds legs r) := fun r =>
    spine_subset_box.trans (box_subset_within _)
  -- the middle lines are disjoint
  obtain ⟨G, hG, hGd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun r => 𝓝ˢ (T r '' spine (freeEnds legs r)ᶜ)) fun r r' hr => by
      have hc : ∀ r, IsCompact (T r '' spine (freeEnds legs r)ᶜ) := fun r =>
        (isCompact_spine _).image_of_continuousOn fun p hp =>
          ((hT r).continuousWithinAt hp).mono (hKF r)
      refine (SeparatedNhds.of_isCompact_isCompact (hc r) (hc r') ?_).disjoint_nhdsSet
      rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
      exact hr ((hT r).eq_of_spine h (hT r') hp hp' he.symm).1
  -- the boxes are good near the middle lines
  have key : ∀ r, ∃ N, IsOpen N ∧ spine (freeEnds legs r)ᶜ ⊆ N ∧
      IsThickOn W (freeEnds legs r) (T r) N ∧ ∀ p ∈ N ∩ box, T r p ∈ G r ∧
        ∀ c, ∀ q ∈ box, T r p = F c q → ∃ e top, (r, e) ∈ legs c top ∧ p.2.1 = level e := by
    intro r
    obtain ⟨O, hO, hKO, hs, hi, hOT⟩ := exists_isThickOn_of_nhds (isCompact_spine _)
      (hKF r) (fun p hp p' hp' he => ((hT r).eq_of_spine h (hT r) hp hp' he).2)
      (hT r).exists_isThickOn
    have h1 : ∀ᶠ p in 𝓝ˢ (spine (freeEnds legs r)ᶜ), p ∈ O ∧ (p ∈ box → T r p ∈ G r ∧
        ∀ c, ∀ q ∈ box, T r p = F c q → ∃ e top, (r, e) ∈ legs c top ∧ p.2.1 = level e) := by
      refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
      have h2 := eventually_nhdsWithin_iff.1 (((hT r).continuousWithinAt hp).eventually
        (mem_nhdsSet_iff_forall.1 (hG r) _ (mem_image_of_mem _ hp)))
      have h3 := eventually_all.2 fun c => (hT r).eventually_level h c hp
      filter_upwards [hO.mem_nhds (hKO hp), h2, h3] with p hpO h2 h3
      exact ⟨hpO, fun hpb => ⟨h2 (box_subset_within _ hpb), fun c => h3 c hpb⟩⟩
    obtain ⟨N, hN, hKN, hNp⟩ := mem_nhdsSet_iff_exists.1 h1
    have hNO : N ∩ within (freeEnds legs r) ⊆ O ∩ within (freeEnds legs r) :=
      fun p hp => ⟨(hNp hp.1).1, hp.2⟩
    exact ⟨N, hN, hKN, ⟨hs.mono hNO, hi.mono hNO, fun p hp => hOT p (hNO hp)⟩,
      fun p hp => (hNp hp.1).2 hp.2⟩
  choose N hN hKN hNT hNp using key
  refine h.exists_thickens_of_neighbourhoods hT hN hKN hNT (fun r r' p hp p' hp' he => ?_)
    fun r c p hp q hq he => (hNp r p hp).2 c q hq he
  by_contra hr
  exact (hGd hr).ne_of_mem (hNp r p hp).1 (hNp r' p' hp').1 he

end FramedGraph

end FurtherTheory.GraphHQFT
