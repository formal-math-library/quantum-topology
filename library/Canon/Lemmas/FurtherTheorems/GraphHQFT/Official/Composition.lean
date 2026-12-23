/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.PartPortion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Form
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.RunsOn

/-!
# Composites of coloured cobordisms as composed upright graphs

Two coloured cobordisms are glued along a coloured surface.  Where arcs meet in the surface a coupon
is inserted in which they run on.  If it is passed upwards it is turned by half a turn.  Then the
upright graph of the composite is composed of those of the two cobordisms.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphCobordism.leftPortion`, `rightPortion`: the upright graphs of the
  pieces in that of the glued cobordism.
* `FurtherTheorems.GraphHQFT.GraphCobordism.composition`: the composed upright graph.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.exists_runsOn`: the arcs run on in the inserted coupon.
-/

open Set CategoryTheory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A point of a coupon with one arc on each base that is turned such that the end `e` of an arc is
on its base `!e`. -/
theorem halfTurn_eq_joint (e top : Bool) (s h z : ℝ) : halfTurn (e == top) (portPlace 1 0 s, h, z) =
    joint 1 0 e top s ((h - level !e) / 3) z := by
  cases e <;> cases top <;> refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
    simp [joint, halfTurn, subBox, portPlace, level] <;> ring

/-- Two arcs run on in one another in a coupon that is turned upright: they meet at some height. -/
theorem exists_height_of_isInserted {P₀ P₁ Q : GGraph X x} {j₀ : P₀.space.W → Q.space.W}
    {j₁ : P₁.space.W → Q.space.W} {r₀ : Fin P₀.graph.arcs} {r₁ : Fin P₁.graph.arcs} {e : Bool}
    {c : Fin Q.graph.coupons} (H : ∃ t, IsInserted j₀ (r₀, e) c false (Icc 0 t) ∧
      IsInserted j₁ (r₁, !e) c true (Icc t 1)) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      (∀ h ∈ uIcc (level !e) t, h ≠ level (!e) → ∃ t' ∈ Icc (0 : ℝ) 1,
        Q.graph.coupon c (halfTurn (!e) (portPlace 1 0 s, h, z)) =
          j₀ (P₀.graph.arc r₀ (s, t', z))) ∧
      ∀ h ∈ uIcc (level e) t, h ≠ level e → ∃ t' ∈ Icc (0 : ℝ) 1,
        Q.graph.coupon c (halfTurn (!e) (portPlace 1 0 s, h, z)) =
          j₁ (P₁.graph.arc r₁ (s, t', z)) := by
  obtain ⟨t, h₀, h₁⟩ := H
  have hl : ∀ h, 0 < h → h ≤ max 0 (min t 1) → h ∈ Icc 0 t := fun h hh hm => by
    rcases le_max_iff.1 hm with h' | h'
    exacts [(hh.not_ge h').elim, ⟨hh.le, h'.trans (min_le_left _ _)⟩]
  have hr : ∀ h, h < 1 → max 0 (min t 1) ≤ h → h ∈ Icc t 1 := fun h hh hm =>
    ⟨(min_le_iff.1 ((le_max_right _ _).trans hm)).resolve_right hh.not_ge, hh.le⟩
  have ht : max 0 (min t 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  generalize max 0 (min t 1) = m at hl hr ht
  have key₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ h,
      (halfTurn (e == false) (portPlace 1 0 s, h, 0)).2.1 ∈ Icc 0 t → ∃ t ∈ Icc (0 : ℝ) 1,
        Q.graph.coupon c (halfTurn (e == false) (portPlace 1 0 s, h, z)) =
          j₀ (P₀.graph.arc r₀ (s, t, z)) := fun s hs z hz h hh => by
    rw [halfTurn_eq_joint] at hh ⊢
    exact h₀ s hs _ hh z hz
  have key₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ h,
      (halfTurn ((!e) == true) (portPlace 1 0 s, h, 0)).2.1 ∈ Icc t 1 → ∃ t ∈ Icc (0 : ℝ) 1,
        Q.graph.coupon c (halfTurn ((!e) == true) (portPlace 1 0 s, h, z)) =
          j₁ (P₁.graph.arc r₁ (s, t, z)) := fun s hs z hz h hh => by
    rw [halfTurn_eq_joint] at hh ⊢
    exact h₁ s hs _ hh z hz
  have hb : ∀ h : ℝ, 1 + -1 * h = 1 - h := fun h => by ring
  cases e
  · refine ⟨1 - m, ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun s hs z hz =>
      ⟨fun h hh hn => key₀ s hs z hz h ?_, fun h hh hn => key₁ s hs z hz h ?_⟩⟩
    · have hh : h ∈ uIcc 1 (1 - m) := hh
      rw [uIcc_of_ge (by linarith [ht.1])] at hh
      have := lt_of_le_of_ne hh.2 hn
      exact mem_of_eq_of_mem (hb h) (hl (1 - h) (by linarith) (by linarith [hh.1]))
    · have hh : h ∈ uIcc 0 (1 - m) := hh
      rw [uIcc_of_le (by linarith [ht.2])] at hh
      have := lt_of_le_of_ne' hh.1 hn
      exact mem_of_eq_of_mem (hb h) (hr (1 - h) (by linarith) (by linarith [hh.2]))
  · refine ⟨m, ht, fun s hs z hz =>
      ⟨fun h hh hn => key₀ s hs z hz h ?_, fun h hh hn => key₁ s hs z hz h ?_⟩⟩
    · have hh : h ∈ uIcc 0 m := hh
      rw [uIcc_of_le ht.1] at hh
      exact hl h (lt_of_le_of_ne' hh.1 hn) hh.2
    · have hh : h ∈ uIcc 1 m := hh
      rw [uIcc_of_ge ht.2] at hh
      exact hr h (lt_of_le_of_ne hh.2 hn) hh.1

/-- The end of an arc is kept unless it is on a part of the boundary that is carried into the
interior. -/
theorem arc_level_of_isPart {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : GGraph.IsPart g h j arc coupon) {r e}
    (hn : P.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W →
      j (P.graph.tip (r, e)) ∉ (𝓡∂ (2 + 1)).interior Q.space.W)
    {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    j (P.graph.arc r (s, level e, z)) = Q.graph.arc (arc r) (s, level e, z) := by
  obtain ⟨t, -, h, rfl | ⟨e', hb, hi, h₁, -⟩⟩ :=
    F.2.2.1 r (s, level e, z) ⟨hs, RibbonGraph.level_mem e, hz⟩
  · exact h.symm
  · obtain rfl : e' = e := by
      cases e <;> cases e' <;> first | rfl | norm_num [level] at h₁
    exact (hn hb hi).elim

namespace GraphCobordism

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}
  {W₀ : GraphCobordism M N} {W₁ : GraphCobordism N L} {W : GraphCobordism M L}
  {f : W₀.bare.xBase₁.XHomeomorph W₁.bare.xBase₀}
  (F : ExactGraph.Gluing W₀.toExactGraph W₁.toExactGraph W.toExactGraph f)
  (h₀ : ∀ c, IsUprightAt (W₀.straightened F.g₀).graph c)
  (h₁ : ∀ c, IsUprightAt (W₁.straightened F.g₁).graph c)
  (h : ∀ c, IsUprightAt (W.straightened F.g).graph c)

/-- The first graph in the glued one. -/
def leftPortion : (UprightGraph.ofRibbonGraph h₀).Portion (UprightGraph.ofRibbonGraph h) :=
  GraphPart.toPortion (P := (straighten (W₀.withMap F.g₀)).toMappedGraph)
    (Q := (straighten (W.withMap F.g)).toMappedGraph) (j := ⟨F.j₀, F.isClosedEmbedding₀.continuous⟩)
    (isPart_straighten (P := W₀.withMap F.g₀) (Q := W.withMap F.g) F.isPart₀) F.contMDiff₀
    F.isClosedEmbedding₀.injective F.isPreserving₀ h₀ h

/-- The second graph in the glued one. -/
def rightPortion : (UprightGraph.ofRibbonGraph h₁).Portion (UprightGraph.ofRibbonGraph h) :=
  GraphPart.toPortion (P := (straighten (W₁.withMap F.g₁)).toMappedGraph)
    (Q := (straighten (W.withMap F.g)).toMappedGraph) (j := ⟨F.j₁, F.isClosedEmbedding₁.continuous⟩)
    (isPart_straighten (P := W₁.withMap F.g₁) (Q := W.withMap F.g) F.isPart₁) F.contMDiff₁
    F.isClosedEmbedding₁.injective F.isPreserving₁ h₁ h

include F in
/-- The pieces meet in the surface, which is inside. -/
theorem mem_boundary_of_eq {v : W₀.space.W} {v' : W₁.space.W} (e : F.j₀ v = F.j₁ v') :
    v ∈ (𝓡∂ (2 + 1)).boundary W₀.space.W ∧ v' ∈ (𝓡∂ (2 + 1)).boundary W₁.space.W ∧
      F.j₀ v ∉ (𝓡∂ (2 + 1)).boundary W.space.W := by
  obtain ⟨m, rfl, rfl⟩ := ColouredXGraph.exists_eq_of_gluing F.toManifoldGluing e
  refine ⟨W₀.space.range_union.subset (.inr ⟨m, rfl⟩), W₁.space.range_union.subset (.inl ⟨_, rfl⟩),
    fun hb => ?_⟩
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := W.space.range_union.superset hb
  · obtain ⟨a, rfl⟩ := F.base₀.toDiffeomorph.surjective a
    exact W₀.space.disjoint_range.ne_of_mem ⟨a, rfl⟩ ⟨m, rfl⟩
      (F.isClosedEmbedding₀.injective ((F.incl₀_comp a).trans ha))
  · obtain ⟨a, rfl⟩ := F.base₁.toDiffeomorph.surjective a
    exact W₁.space.disjoint_range.ne_of_mem ⟨_, rfl⟩ ⟨a, rfl⟩
      (F.isClosedEmbedding₁.injective ((e.symm.trans ha.symm).trans (F.incl₁_comp a).symm))

section Join

variable (b : W₀.graph.TipIn (range W₀.space.incl₁))

/-- An arc of the first graph that ends below in the surface passes the inserted coupon upwards. -/
theorem upsideDown_join : upsideDown W.graph (F.join b) = !b.1.2 := by
  have key : ∀ {l : List (Fin W.graph.arcs × Bool)} {r e}, l = [(r, e)] →
      ∀ t, (l.length = 1 ∧ ∀ i, (l.get i).2 = t) ↔ e = t := by
    rintro _ r e rfl t
    simp
  have h : IsUpsideDown W.graph (F.join b) ↔ b.1.2 = false := by
    refine Bool.forall_bool.trans (((key (F.legs_join₀ b) false).and
      (key (F.legs_join₁ b) true)).trans ?_)
    rw [F.mark_snd b]
    cases b.1.2 <;> simp
  classical exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (h.trans (by cases b.1.2 <;> simp)))

theorem join_notMem_range : F.join b ∉ range (Sum.elim F.coupon₀ F.coupon₁) := by
  rintro ⟨c, hc⟩
  exact Sum.inl_ne_inr (F.bijective_coupon.1 (a₁ := .inl c) (a₂ := .inr b) hc)

theorem length_join (top : Bool) :
    ((W.straightened F.g).graph.legs (F.join b) top).length = 1 := by
  have : ∀ top, (W.graph.legs (F.join b) top).length = 1
    | false => congrArg List.length (F.legs_join₀ b)
    | true => congrArg List.length (F.legs_join₁ b)
  exact this _

theorem legs_join (top : Bool) : (W.straightened F.g).graph.legs (F.join b) top =
    W.graph.legs (F.join b) (!b.1.2 ^^ top) :=
  congrArg (fun t => W.graph.legs (F.join b) (t ^^ top)) (upsideDown_join F b)

theorem exists_leg_join₀ : ∃ i, (UprightGraph.ofRibbonGraph h).leg (!b.1.2) ⟨F.join b, i⟩ =
    F.arc₀ b.1.1 := by
  refine ((UprightGraph.mem_legs_iff h (e := b.1.2)).1 ?_).2
  rw [legs_join, Bool.xor_self, F.legs_join₀]
  exact List.mem_singleton_self _

theorem exists_leg_join₁ :
    ∃ i, (UprightGraph.ofRibbonGraph h).leg (!(F.mark b).1.2) ⟨F.join b, i⟩ =
      F.arc₁ (F.mark b).1.1 := by
  refine ((UprightGraph.mem_legs_iff h (e := (F.mark b).1.2)).1 ?_).2
  rw [legs_join, F.mark_snd, Bool.not_not, Bool.not_xor_self, F.legs_join₁, F.mark_snd]
  exact List.mem_singleton_self _

theorem coupon_join (p : ℝ × ℝ × ℝ) : (W.straightened F.g).graph.coupon (F.join b) p =
    W.graph.coupon (F.join b) (halfTurn (!b.1.2) p) :=
  congrArg (fun t => W.graph.coupon (F.join b) (halfTurn t p)) (upsideDown_join F b)

/-- **Both arcs run on in the inserted coupon**, up to the height where they end on the boundary. -/
theorem exists_runsOn (hi : ∃ t, IsInserted F.j₀ b.1 (F.join b) false (Icc 0 t) ∧
      IsInserted F.j₁ (F.mark b).1 (F.join b) true (Icc t 1)) : ∃ t ∈ Icc (0 : ℝ) 1,
    ((leftPortion F h₀ h).RunsOn b.1.1 b.1.2 (F.join b) t ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
        (W.straightened F.g).graph.coupon (F.join b) (portPlace 1 0 s, t, z) ∈
          F.j₀ '' (𝓡∂ (2 + 1)).boundary W₀.space.W) ∧
    (rightPortion F h₁ h).RunsOn (F.mark b).1.1 (F.mark b).1.2 (F.join b) t ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
        (W.straightened F.g).graph.coupon (F.join b) (portPlace 1 0 s, t, z) ∈
          F.j₁ '' (𝓡∂ (2 + 1)).boundary W₁.space.W := by
  have he : (F.mark b).1 = ((F.mark b).1.1, !b.1.2) := Prod.ext rfl (F.mark_snd b)
  rw [he] at hi
  obtain ⟨t, ht, H⟩ := exists_height_of_isInserted hi
  obtain ⟨i₀, hl₀⟩ := exists_leg_join₀ F h b
  obtain ⟨i₁, hl₁⟩ := exists_leg_join₁ F h b
  have H₀ : (leftPortion F h₀ h).RunsOn b.1.1 b.1.2 (F.join b) t :=
    UprightGraph.Portion.runsOn_of_ne hl₀ (length_join F b false) fun s hs z hz h' hh hn => by
      obtain ⟨t', ht', e⟩ := (H s hs z hz).1 h' hh hn
      exact ⟨t', ht', (coupon_join F b _).trans e⟩
  have H₁ : (rightPortion F h₁ h).RunsOn (F.mark b).1.1 (F.mark b).1.2 (F.join b) t :=
    UprightGraph.Portion.runsOn_of_ne hl₁ (length_join F b false) fun s hs z hz h' hh hn => by
      rw [F.mark_snd, Bool.not_not] at hh hn
      obtain ⟨t', ht', e⟩ := (H s hs z hz).2 h' hh hn
      exact ⟨t', ht', (coupon_join F b _).trans e⟩
  refine ⟨t, ht, ⟨H₀, fun s hs z hz => ?_⟩, H₁, fun s hs z hz => ?_⟩ <;>
    obtain ⟨t₀, -, e₀⟩ := H₀ s hs z hz t right_mem_uIcc <;>
    obtain ⟨t₁, -, e₁⟩ := H₁ s hs z hz t right_mem_uIcc
  · exact ⟨_, (mem_boundary_of_eq F (e₀.symm.trans e₁)).1, e₀.symm⟩
  · exact ⟨_, (mem_boundary_of_eq F (e₀.symm.trans e₁)).2.1, e₁.symm⟩

end Join

theorem isComposed (hi : ∀ b, ∃ t, IsInserted F.j₀ b.1 (F.join b) false (Icc 0 t) ∧
      IsInserted F.j₁ (F.mark b).1 (F.join b) true (Icc t 1)) :
    (leftPortion F h₀ h).IsComposed (rightPortion F h₁ h) where
  range_union := F.range_union
  mem_boundary _ _ := mem_boundary_of_eq F
  bijective_arc := F.bijective_arc
  injective_coupon := (F.bijective_coupon.1.comp Sum.inl_injective : _)
  size_join c hc := by
    obtain ⟨c' | b, rfl⟩ := F.bijective_coupon.2 c
    exacts [(hc ⟨c', rfl⟩).elim, length_join F b false]
  isOn := (leftPortion F h₀ h).isOn_of_forall fun r e => by
    by_cases ht : W₀.graph.tip (r, e) ∈ range W₀.space.incl₁
    · obtain ⟨t, ht', H, -⟩ := exists_runsOn F h₀ h₁ h ⟨(r, e), ht⟩ (hi _)
      obtain ⟨i, hi⟩ := exists_leg_join₀ F h ⟨(r, e), ht⟩
      exact .inr ⟨_, join_notMem_range F _, i, hi, length_join F _ false, t, ht', H⟩
    · refine .inl fun s hs z hz => arc_level_of_isPart F.isPart₀ (fun hb => ?_) hs hz
      obtain ⟨m, hm⟩ := (W₀.space.range_union.superset hb).resolve_right ht
      refine disjoint_right.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary ?_
      exact W.space.range_union.subset (.inl ⟨_, (F.incl₀_comp m).symm.trans (congrArg F.j₀ hm)⟩)
  isOn' := (rightPortion F h₁ h).isOn_of_forall fun r e => by
    by_cases ht : W₁.graph.tip (r, e) ∈ range W₁.space.incl₀
    · obtain ⟨b, hb⟩ := F.mark.surjective ⟨(r, e), ht⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Subtype.val hb)
      obtain ⟨t, ht', -, H⟩ := exists_runsOn F h₀ h₁ h b (hi b)
      obtain ⟨i, hi⟩ := exists_leg_join₁ F h b
      exact .inr ⟨_, join_notMem_range F b, i, hi, length_join F b false, t, ht', H⟩
    · refine .inl fun s hs z hz => arc_level_of_isPart F.isPart₁ (fun hb => ?_) hs hz
      obtain ⟨m, hm⟩ := (W₁.space.range_union.superset hb).resolve_left ht
      refine disjoint_right.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary ?_
      exact W.space.range_union.subset (.inr ⟨_, (F.incl₁_comp m).symm.trans (congrArg F.j₁ hm)⟩)

/-- **A glued coloured cobordism as a composed upright graph**, after the coupons that arcs pass
upwards have been turned. -/
def composition (hf : ∀ m, f.toDiffeomorph (W₀.target.toDiffeomorph m) = W₁.source.toDiffeomorph m)
    (hi : ∀ b, ∃ t, IsInserted F.j₀ b.1 (F.join b) false (Icc 0 t) ∧
      IsInserted F.j₁ (F.mark b).1 (F.join b) true (Icc t 1))
    (hs : W₀.source.Extends W.source id F.colouringIso₀)
    (ht : W₁.target.Extends W.target id F.colouringIso₁) :
    UprightCobordism.Composition (markedForm h₀ (W₀.straightRep F.g₀))
      (markedForm h₁ (W₁.straightRep F.g₁)) (markedForm h (W.straightRep F.g)) where
  left := leftPortion F h₀ h
  right := rightPortion F h₁ h
  isComposed := isComposed F h₀ h₁ h hi
  left_inl := hs.1
  right_inr := ht.1
  left_inr n := (F.glue _).trans (congrArg (fun m => F.j₁ (W₁.space.incl₀ m)) (hf n))
  map_left := GraphPart.agree_toPortion (P := (straighten (W₀.withMap F.g₀)).toMappedGraph)
    (Q := (straighten (W.withMap F.g)).toMappedGraph) _ _ _ _ h₀ h
  map_right := GraphPart.agree_toPortion (P := (straighten (W₁.withMap F.g₁)).toMappedGraph)
    (Q := (straighten (W.withMap F.g)).toMappedGraph) _ _ _ _ h₁ h

end GraphCobordism

end FurtherTheorems.GraphHQFT

end
