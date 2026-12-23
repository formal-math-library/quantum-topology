/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Line

/-!
# The body of a graph without one coupon

The body of a graph with cut arcs is that of the graph without the coupon `D` and the box of `D`.
These meet in the port of `D`, the middle third of the box.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.image_spliced`: the joined arc.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.body_erase_union`, `body_erase_inter`: the body.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.support_erase_inter`: the points of the graph.
-/

open Set RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}

/-- Where an arc meets a coupon, it is at an end of a port. -/
theorem exists_port_eq {a : Γ.Arc} {i : Bool} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : Γ.arc a i p = Γ.coupon c q) :
    ∃ j, (Γ.foot a j).1 = c ∧ Γ.arc a i p = Γ.port (Γ.foot a j) (p.1, level j, p.2.2) := by
  obtain ⟨j, hj, ht, hc⟩ := Γ.exists_foot_of_eq hp hq h
  obtain ⟨δ, hδ, H⟩ := Γ.arc_foot a j
  have key := H p.1 hp.1 p.2.2 hp.2.2 0 (by simpa using hδ)
  rw [add_zero, mul_zero, add_zero, hj, ← ht] at key
  exact ⟨j, hc, key⟩

namespace IsErasable

variable {D : Fin Γ.coupons} {e : Bool} (h : Γ.IsErasable D e)

include h

/-- **The joined arc** runs along the arc above the coupon, through its port and along the arc
below it. -/
theorem image_spliced : h.spliced '' box = Γ.arc (Γ.above D) true '' box ∪
    (Γ.port (Γ.first D) '' box ∪ Γ.arc (Γ.first D) false '' box) := by
  have hH := intermediate_value_Icc zero_le_one
    (contDiff_spliceHeight (Γ.place D e)).continuous.continuousOn
  rw [spliceHeight_zero, spliceHeight_one] at hH
  refine subset_antisymm ?_ (union_subset ?_ (union_subset ?_ ?_))
  · rintro _ ⟨⟨s, u, z⟩, ⟨hs, hu, hz⟩, rfl⟩
    rcases h.exists_spliced_eq (p := (s, u, z)) ⟨hs, hu, hz⟩ with
      ⟨t, ht, h', -⟩ | ⟨t, ht, h'⟩ | ⟨t, ht, h', -⟩
    · exact .inl ⟨(s, t, z), ⟨hs, ht, hz⟩, h'.symm⟩
    · exact .inr (.inl ⟨(s, t, z), ⟨hs, ht, hz⟩, h'.symm⟩)
    · exact .inr (.inr ⟨(s, t, z), ⟨hs, ht, hz⟩, h'.symm⟩)
  all_goals
    rintro _ ⟨⟨s, t, z⟩, ⟨hs, ⟨h₀ : 0 ≤ t, h₁ : t ≤ 1⟩, hz⟩, rfl⟩
  · obtain ⟨u, hu, e⟩ := hH (show 3 * t + 1 ∈ Icc (-3 : ℝ) 4 by constructor <;> linarith)
    refine ⟨(s, u, z), ⟨hs, hu, hz⟩, (h.spliced_of_one_le (p := (s, u, z)) ⟨hs, trivial, hz⟩
      ?_).trans (congrArg _ (Prod.ext rfl (Prod.ext ?_ rfl)))⟩ <;> simp only [lift, e] <;> linarith
  · obtain ⟨u, hu, e⟩ := hH (show t ∈ Icc (-3 : ℝ) 4 by constructor <;> linarith)
    exact ⟨(s, u, z), ⟨hs, hu, hz⟩, (h.spliced_of_mem_Icc (p := (s, u, z)) ⟨hs, trivial, hz⟩
      (e.symm ▸ ⟨h₀, h₁⟩)).trans (congrArg _ (Prod.ext rfl (Prod.ext e rfl)))⟩
  · obtain ⟨u, hu, e⟩ := hH (show 3 * t - 3 ∈ Icc (-3 : ℝ) 4 by constructor <;> linarith)
    refine ⟨(s, u, z), ⟨hs, hu, hz⟩, (h.spliced_of_le_zero (p := (s, u, z)) ⟨hs, trivial, hz⟩
      ?_).trans (congrArg _ (Prod.ext rfl (Prod.ext ?_ rfl)))⟩ <;> simp only [lift, e] <;> linarith

/-- The old arcs at the start and at the end of the joined arc. -/
theorem exists_old_eq : ∃ b, h.old b false = Γ.above D ∧ h.old b true = Γ.first D ∧
    h.restArc b (!e) = h.spliced := by
  obtain ⟨b, h₀⟩ : ∃ b, h.old b false = Γ.above D :=
    ⟨h.keepArc.symm ⟨_, h.above_ne⟩, congrArg Subtype.val (h.keepArc.apply_symm_apply _)⟩
  have h₁ := h.old_true_of_eq h₀
  refine ⟨b, h₀, h₁, h.restArc_of_mem h₀ ?_⟩
  have := h.notMem_cut
  cases e
  exacts [h₁ ▸ this, h₀ ▸ this]

theorem image_restArc_subset (b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c)))
    (i : Bool) : h.restArc b i '' box ⊆ h.erase.body :=
  fun _ hx => .inr (mem_iUnion₂.2 ⟨b, i, hx⟩)

theorem image_spliced_subset : h.spliced '' box ⊆ h.erase.body := by
  obtain ⟨b, -, -, hb⟩ := h.exists_old_eq
  exact hb ▸ h.image_restArc_subset b (!e)

/-- The old arcs are in the body. -/
theorem image_arc_subset (a : Γ.Arc) (i : Bool) : Γ.arc a i '' box ⊆ h.erase.body := by
  have key : ∀ b j, h.restArc b j = Γ.arc a i → Γ.arc a i '' box ⊆ h.erase.body :=
    fun b j hb => hb ▸ h.image_restArc_subset b j
  have hs := h.image_spliced_subset
  rw [h.image_spliced, union_subset_iff, union_subset_iff] at hs
  obtain ⟨b₀, h₀, h₁, -⟩ := h.exists_old_eq
  by_cases ha : a = Γ.above D
  · subst ha
    cases i
    · by_cases hc : Γ.above D ∈ Γ.cut
      · exact key b₀ false (by rw [h.restArc_of_mem_cut (h₀.symm ▸ hc), h₀])
      · exact Γ.arc_eq _ hc ▸ hs.1
    · exact hs.1
  by_cases ha' : a = Γ.first D
  · subst ha'
    cases i
    · exact hs.2.2
    · by_cases hc : Γ.first D ∈ Γ.cut
      · exact key b₀ true (by rw [h.restArc_of_mem_cut (h₁.symm ▸ hc), h₁])
      · exact Γ.arc_eq _ hc ▸ hs.2.2
  · have hb : h.old (h.keepArc.symm ⟨a, ha'⟩) false = a :=
      congrArg Subtype.val (h.keepArc.apply_symm_apply _)
    refine key _ i ((h.restArc_of_ne (hb.trans_ne ha)).trans ?_)
    cases i
    exacts [congrArg (Γ.arc · _) hb,
      congrArg (Γ.arc · _) ((h.old_true_of_ne (hb.trans_ne ha)).trans hb)]

/-- **The body** of the graph is that of the graph without the coupon `D` and the box of `D`. -/
theorem body_erase_union : h.erase.body ∪ Γ.coupon D '' box = Γ.body := by
  have hD : Γ.coupon D '' box ⊆ Γ.body := fun _ hx => .inl (mem_iUnion.2 ⟨D, hx⟩)
  refine subset_antisymm (union_subset (union_subset (iUnion_subset fun c x hx =>
    .inl (mem_iUnion.2 ⟨Γ.keep D c, hx⟩)) (iUnion₂_subset fun b i => ?_)) hD)
      (union_subset (iUnion_subset fun c => ?_)
        (iUnion₂_subset fun a i => (h.image_arc_subset a i).trans subset_union_left))
  · rintro _ ⟨p, hp, rfl⟩
    rcases h.exists_restArc_eq (b := b) (i := i) hp with ⟨j, k, q, hq, h'⟩ | ⟨-, q, hq, h'⟩
    · exact .inr (mem_iUnion₂.2 ⟨_, _, q, hq, h'.symm⟩)
    · exact hD ⟨q, hq, h'.symm⟩
  · by_cases hc : c = D
    · exact subset_union_of_subset_right (hc ▸ subset_rfl) _
    · refine subset_union_of_subset_left (subset_union_of_subset_left ?_ _) _
      refine subset_iUnion_of_subset ((Γ.keep D).symm ⟨c, hc⟩) ?_
      simp only [Equiv.apply_symm_apply]
      rfl

/-- The coupon `D` meets arcs at the ends of its port. -/
theorem exists_port_eq {a : Γ.Arc} {i : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h' : Γ.arc a i p ∈ Γ.coupon D '' box) :
    ∃ j, Γ.arc a i p = Γ.port (Γ.first D) (p.1, level j, p.2.2) := by
  obtain ⟨q, hq, e⟩ := h'
  obtain ⟨j, hc, e⟩ := CutGraph.exists_port_eq hp hq e.symm
  exact ⟨j, h.eq_first hc ▸ e⟩

omit h in
theorem image_port_subset : Γ.port (Γ.first D) '' box ⊆ Γ.coupon D '' box := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, Γ.portPlace_mem_box (Γ.first D) hp, rfl⟩

/-- **The body and the box of `D`** meet in the port of `D`. -/
theorem body_erase_inter : h.erase.body ∩ Γ.coupon D '' box = Γ.port (Γ.first D) '' box := by
  refine subset_antisymm ?_ (subset_inter ?_ image_port_subset)
  · rintro x ⟨hx | hx, hD⟩
    · obtain ⟨c, hx⟩ := mem_iUnion.1 hx
      exact (disjoint_left.1 (Γ.coupon_disjoint _ _ (Γ.keep D c).2) hx hD).elim
    · obtain ⟨b, i, p, hp, rfl⟩ := mem_iUnion₂.1 hx
      change h.restArc b i p ∈ _ at hD
      have key : ∀ {a : Γ.Arc} {k : Bool}, h.restArc b i p ∈ Γ.arc a k '' box →
          h.restArc b i p ∈ Γ.port (Γ.first D) '' box := by
        rintro a k ⟨q, hq, e⟩
        obtain ⟨j, hj⟩ := h.exists_port_eq hq (e.symm ▸ hD)
        exact ⟨(q.1, level j, q.2.2), ⟨hq.1, by cases j <;> simp [level], hq.2.2⟩, hj.symm.trans e⟩
      by_cases hb : h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut
      · have hs : h.restArc b i p ∈ h.spliced '' box :=
          ⟨p, hp, (congrFun (h.restArc_of_mem hb.1 hb.2) p).symm⟩
        rw [h.image_spliced] at hs
        exact hs.elim key (Or.elim · id key)
      · exact key ⟨p, hp, (congrFun (if_neg hb) p).symm⟩
  · have hs := h.image_spliced_subset
    rw [h.image_spliced, union_subset_iff, union_subset_iff] at hs
    exact hs.2.1

/-- The middle line of an arc runs along middle lines of old arcs and of the port. -/
theorem exists_middle_eq (b : (c : Fin (Γ.coupons - 1)) × Fin (Γ.size (Γ.keep D c))) (i : Bool)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ ({1 / 2} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) :
    (∃ a k, h.restArc b i p ∈ Γ.arc a k '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ∨
      h.restArc b i p ∈ Γ.port (Γ.first D) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) := by
  obtain ⟨h₁, h₂, h₃⟩ := hp
  by_cases hb : h.old b false = Γ.above D ∧ h.old b i ∉ Γ.cut
  · rw [h.restArc_of_mem hb.1 hb.2]
    have hp : p ∈ box := ⟨h₁ ▸ by norm_num, h₂, h₃ ▸ by norm_num⟩
    rcases h.exists_spliced_eq hp with ⟨t, ht, e, -⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e, -⟩
    · exact .inl ⟨_, _, (p.1, t, p.2.2), ⟨h₁, ht, h₃⟩, e.symm⟩
    · exact .inr ⟨(p.1, t, p.2.2), ⟨h₁, ht, h₃⟩, e.symm⟩
    · exact .inl ⟨_, _, (p.1, t, p.2.2), ⟨h₁, ht, h₃⟩, e.symm⟩
  · exact .inl ⟨_, _, p, ⟨h₁, h₂, h₃⟩, (congrFun (if_neg hb) p).symm⟩

/-- In the box of `D` the points of the graph without this coupon are in the middle of its port. -/
theorem support_erase_inter : h.erase.support ∩ Γ.coupon D '' box ⊆
    Γ.port (Γ.first D) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) := by
  rintro x ⟨hx | hx, hD⟩
  · obtain ⟨c, p, ⟨h₁, h₂, h₃⟩, rfl⟩ := mem_iUnion.1 hx
    exact (disjoint_left.1 (Γ.coupon_disjoint _ _ (Γ.keep D c).2)
      ⟨p, ⟨h₁, h₂, h₃ ▸ by norm_num⟩, rfl⟩ hD).elim
  · obtain ⟨b, i, p, hp, rfl⟩ := mem_iUnion₂.1 hx
    rcases h.exists_middle_eq b i hp with ⟨a, k, q, ⟨h₁, h₂, h₃⟩, e⟩ | hx
    · change h.restArc b i p ∈ _ at hD
      obtain ⟨j, hj⟩ := h.exists_port_eq (p := q) ⟨h₁ ▸ by norm_num, h₂, h₃ ▸ by norm_num⟩
        (by rwa [e])
      exact ⟨(q.1, level j, q.2.2), ⟨h₁, by cases j <;> simp [level], h₃⟩, hj.symm.trans e⟩
    · exact hx

end IsErasable

end FurtherTheorems.GraphHQFT.CutGraph

end
