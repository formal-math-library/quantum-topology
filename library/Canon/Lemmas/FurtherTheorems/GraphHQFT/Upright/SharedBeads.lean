/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.BisectionExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.HeightChange

/-!
# Beads on an upright graph and on its refinements

## Main results

* `FurtherTheorems.GraphHQFT.UprightCobordism.exists_bisection_of_lt`: beads near the upper ends of the
  arcs of an upright graph are beads on arcs of a refinement.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightCobordism

open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  {P P' : UprightCobordism M N} {f : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P'.space.W}
  (F : P'.graph.Refinement P.graph f) (hf : ∀ m, f (P.place m) = P'.place m)

include hf

/-- The last arc of the refinement on an arc. -/
theorem exists_last (r : P.graph.Arc) : ∃ r', F.arc r' = r ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ z ∈ Icc (-1 : ℝ) 1, P'.graph.arc r' (s, 1, z) = f (P.graph.arc r (s, 1, z)) := by
  by_cases h : r ∈ range (P.graph.leg false)
  · obtain ⟨⟨c, i⟩, rfl⟩ := h
    refine ⟨P'.graph.leg false ⟨F.coupon c, i.cast (F.size_eq c).symm⟩, F.arc_leg false c _,
      fun s hs z hz => ?_⟩
    have h₁ := P'.graph.arc_level false ⟨F.coupon c, i.cast (F.size_eq c).symm⟩ hs hz
    have h₂ := P.graph.arc_level false ⟨c, i⟩ hs hz
    refine h₁.trans (Eq.trans ?_ (congrArg f h₂.symm))
    refine Eq.trans ?_ (F.coupon_eq c ⟨portPlace_mem i hs, level_mem false, hz⟩)
    simp [F.size_eq]
  · obtain ⟨i, rfl, hi⟩ := P.exists_arcAt r true h
    refine ⟨P'.arcAt i, arc_arcAt F hf i, fun s hs z hz => ?_⟩
    have h₁ := P'.tile_eq i (s, z) ⟨hs, hz⟩
    rw [hi] at h₁
    have h₂ := P.tile_eq i (s, z) ⟨hs, hz⟩
    rw [hi] at h₂
    exact h₁.symm.trans ((hf _).symm.trans (congrArg f h₂))

/-- The heights of the last arc of the refinement on an arc. -/
theorem exists_last_height (r : P.graph.Arc) : ∃ r', F.arc r' = r ∧ ∃ θ : ℝ × ℝ × ℝ → ℝ,
    ContinuousOn θ box ∧ (∀ p ∈ box, P'.graph.arc r' p = f (P.graph.arc r (p.1, θ p, p.2.2))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, 1 ≤ θ (s, 1, z)) ∧
        ∃ a ∈ Ico (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, θ (s, 0, z) ≤ a := by
  obtain ⟨r', rfl, h⟩ := exists_last F hf r
  choose! θ hθ he using F.arc_eq r'
  have hc := continuousOn_height (F.continuousOn_comp_arc _) (F.injOn_comp_arc _)
    (P'.graph.continuousOn_arc r') hθ he
  have h₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, 1 = θ (s, 1, z) := fun s hs z hz => by
    have hb : (s, 1, z) ∈ box := ⟨hs, by simp, hz⟩
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (F.injOn_comp_arc _ hb ⟨hs, hθ _ hb, hz⟩
      ((h s hs z hz).symm.trans (he _ hb)))
  refine ⟨r', rfl, θ, hc, he, fun s hs z hz => (h₁ s hs z hz).le, ?_⟩
  obtain ⟨q, hq, hm⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)).exists_isMaxOn ⟨(0, 0), by simp⟩
      (f := fun q => θ (q.1, 0, q.2)) (hc.comp (by fun_prop) fun q hq => ⟨hq.1, by simp, hq.2⟩)
  have hb : (q.1, 0, q.2) ∈ box := ⟨hq.1, by simp, hq.2⟩
  refine ⟨_, ⟨(hθ _ hb).1, (hθ _ hb).2.lt_of_ne fun e => ?_⟩,
    fun s hs z hz => hm (show (s, z) ∈ _ from ⟨hs, hz⟩)⟩
  have hb' : (q.1, 1, q.2) ∈ box := ⟨hq.1, by simp, hq.2⟩
  have := he _ hb
  rw [e] at this
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ((P'.graph.isThick_arc r').injOn_box hb hb'
    (this.trans (h _ hq.1 _ hq.2).symm))
  exact zero_ne_one this

include F in
/-- **Beads near the upper ends of the arcs** are beads on arcs of a refinement. -/
theorem exists_bisection_of_lt (ho : P.space.orientation.IsPreserving P'.space.orientation f) :
    ∃ a : P.graph.Arc → ℝ, (∀ r, a r ∈ Ico (0 : ℝ) 1) ∧ (∀ r, ∀ m ∈ Ioo (a r) 1, ∀ c,
      Disjoint (f ∘ P.graph.arc r '' slab m m) (P'.graph.coupon c '' box)) ∧
      ∀ b : P.graph.Bisection, (∀ r, ∀ p ∈ box, a r < b.height r p) →
        (∀ r c, Disjoint (f ∘ b.bead r '' box) (P'.graph.coupon c '' box)) →
          ∃ b' : P'.graph.Bisection, ∀ r, ∃ r', b'.bead r' = f ∘ b.bead r := by
  choose last hl θ hθ he h₁ a ha h₀ using exists_last_height F hf
  refine ⟨a, ha, fun r m hm c => disjoint_left.2 ?_, fun b hb hbc => ?_⟩
  · rintro _ ⟨⟨s, t, z⟩, hp, rfl⟩ ⟨q, hq, e⟩
    obtain rfl : t = m := le_antisymm hp.2.1.2 hp.2.1.1
    obtain ⟨u, hu, rfl : θ r (s, u, z) = t⟩ := intermediate_value_Ioo
      (f := fun t => θ r (s, t, z)) zero_le_one
      ((hθ r).comp (by fun_prop) fun t ht => ⟨hp.1, ht, hp.2.2⟩)
      ⟨(h₀ r s hp.1 z hp.2.2).trans_lt hm.1, hm.2.trans_le (h₁ r s hp.1 z hp.2.2)⟩
    have hb : (s, u, z) ∈ box := ⟨hp.1, Ioo_subset_Icc_self hu, hp.2.2⟩
    obtain ⟨top, -, -, h⟩ := P'.graph.arc_coupon (last r) c _ hb q hq ((he r _ hb).trans e.symm)
    cases top
    exacts [hu.2.ne h, hu.1.ne' h]
  · have hT : ∀ {g}, IsThick P.space ∅ g → IsThick P'.space ∅ (f ∘ g) := fun hg =>
      hg.comp isOpen_univ f.contMDiff.contMDiffOn
        (fun w _ => (P.space.orientation.preservesAt_toOrientation_iff P'.space.orientation w).2
          (ho w)) f.injective.injOn fun _ _ => mem_univ _
    choose η hη hh H using b.exists_eq_arc
    choose h' η' hη' hh' hm' H' using fun r => exists_isHeight_of_lines (G := f ∘ P.graph.arc r)
      (P'.graph.isThick_arc (last r)) (hθ r) (he r) (h₀ r) (h₁ r) (hη r) (hh r)
      (fun p hp => ⟨hb r p hp, (b.height_mem r p hp).2⟩)
      (hT (isThick_heights (P.graph.isThick_arc r) (hη r) (hh r) (b.height_mem r)))
    have key : ∀ r r', ∀ p ∈ box, ∀ q ∈ box, P'.graph.arc r' p = f (b.bead r q) →
        last r = r' ∧ q.1 ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun r r' p hp q hq e => by
      obtain ⟨t, ht, h₂⟩ := F.arc_eq r' p hp
      have e' := f.injective (h₂.symm.trans e)
      have hb : (p.1, t, p.2.2) ∈ box := ⟨hp.1, ht, hp.2.2⟩
      obtain ⟨-, h₃, -⟩ := b.exists_of_arc hb hq e'
      refine ⟨?_, (b.eq_of_arc _ r _ hb q hq e').2⟩
      by_contra hr
      have hq' : (p.1, q.2.1, p.2.2) ∈ box := ⟨hp.1, hq.2.1, hp.2.2⟩
      refine (P'.graph.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (show
        (p.1, h' r (p.1, q.2.1, p.2.2), p.2.2) ∈ box from
          ⟨hp.1, Ioo_subset_Icc_self (hm' r _ hq'), hp.2.2⟩)) (mem_image_of_mem _ hp)
        (Eq.trans ?_ e.symm)
      have h₄ := H' r p.1 hp.1 q.2.1 ⟨by linarith [hq.2.1.1, hη' r], by linarith [hq.2.1.2, hη' r]⟩
        p.2.2 hp.2.2
      have h₅ := H r p.1 hp.1 q.2.1 ⟨by linarith [hq.2.1.1, hη r], by linarith [hq.2.1.2, hη r]⟩
        p.2.2 hp.2.2
      rw [h₃]
      exact h₄.symm.trans (congrArg f h₅.symm)
    have hli : last.Injective := fun r r' h => by rw [← hl r, ← hl r', h]
    have hbox : ∀ r, IsCompact (f ∘ b.bead r '' box) := fun r =>
      isCompact_box.image_of_continuousOn (f.continuous.comp_continuousOn
        (b.graph.continuousOn_coupon (.inr r)))
    obtain ⟨b₀, hb₀⟩ := P'.graph.exists_bisection (m := fun _ => 1 / 2) (a := 0) (b := 1)
      (O := fun r' => (⋃ r, ⋃ _ : last r ≠ r', f ∘ b.bead r '' box)ᶜ)
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun r' => (isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ =>
        (hbox r).isClosed).isOpen_compl) fun r' => by
        rintro _ ⟨p, hp, rfl⟩ h
        obtain ⟨r, hr, q, hq, e⟩ := mem_iUnion₂.1 h
        exact hr (key r r' p (UprightGraph.slab_subset (by norm_num) hp) q hq e.symm).1
    set β := extend last (fun r => f ∘ b.bead r) b₀.bead
    set θ' := extend last h' b₀.height
    have hβl : ∀ r, β (last r) = f ∘ b.bead r := hli.extend_apply _ _
    have hβ : ∀ r', (∃ r, last r = r' ∧ β r' = f ∘ b.bead r ∧ θ' r' = h' r) ∨
        (∀ r, last r ≠ r') ∧ β r' = b₀.bead r' ∧ θ' r' = b₀.height r' := fun r' => by
      by_cases hr : ∃ r, last r = r'
      · obtain ⟨r, rfl⟩ := hr
        exact .inl ⟨r, rfl, hβl r, hli.extend_apply _ _ _⟩
      · exact .inr ⟨not_exists.1 hr, extend_apply' _ _ _ hr, extend_apply' _ _ _ hr⟩
    refine ⟨{
      bead := β
      height := θ'
      isThick r' := ?_
      height_mem r' := ?_
      exists_eq_arc r' := ?_
      disjoint_bead r' r'' hr := ?_
      disjoint_coupon r' c := ?_
      eq_of_arc r'' r' p hp q hq e := ?_ }, fun r => ⟨last r, hβl r⟩⟩
    · obtain ⟨r, rfl, h, -⟩ | ⟨-, h, -⟩ := hβ r' <;> rw [h]
      exacts [hT (b.isThick r), b₀.isThick r']
    · obtain ⟨r, rfl, -, h⟩ | ⟨-, -, h⟩ := hβ r' <;> rw [h]
      exacts [hm' r, b₀.height_mem r']
    · obtain ⟨r, rfl, h, h''⟩ | ⟨-, h, h''⟩ := hβ r' <;> rw [h, h'']
      · refine ⟨min (η r) (η' r), lt_min (hη r) (hη' r), (hh' r).mono (min_le_right _ _),
          fun s hs t ht z hz => ?_⟩
        have h₂ := min_le_left (η r) (η' r)
        have h₃ := min_le_right (η r) (η' r)
        exact (congrArg f (H r s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz)).trans
          (H' r s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz)
      · exact b₀.exists_eq_arc r'
    · have hd : ∀ r r', last r ≠ r' → Disjoint (f ∘ b.bead r '' box) (b₀.bead r' '' box) :=
        fun r r' hr => disjoint_left.2 fun _ h h' => (hb₀ r').1 h' (mem_iUnion₂.2 ⟨r, hr, h⟩)
      obtain ⟨r, rfl, h, -⟩ | ⟨hn, h, -⟩ := hβ r' <;>
        obtain ⟨s, rfl, h₂, -⟩ | ⟨hn', h₂, -⟩ := hβ r'' <;> rw [h, h₂]
      · rw [image_comp, image_comp]
        exact (disjoint_image_iff f.injective).2 (b.disjoint_bead r s fun h => hr (congrArg last h))
      · exact hd r r'' (hn' r)
      · exact (hd s r' (hn s)).symm
      · exact b₀.disjoint_bead r' r'' hr
    · obtain ⟨r, rfl, h, -⟩ | ⟨-, h, -⟩ := hβ r' <;> rw [h]
      exacts [hbc r c, b₀.disjoint_coupon r' c]
    · obtain ⟨r, rfl, h, -⟩ | ⟨-, h, -⟩ := hβ r' <;> rw [h] at e
      · exact ⟨(key r r'' p hp q hq e).1.symm, (key r r'' p hp q hq e).2⟩
      · exact b₀.eq_of_arc _ _ p hp q hq e

end FurtherTheorems.GraphHQFT.UprightCobordism

end
