/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Insert

/-!
# Coupons carried over from another manifold

The arcs of an upright graph without coupons are carried to parts of arcs of another graph, at ends
on the boundary.  Then coupons on the former are carried over, too.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Stubs`: ends of arcs that come from another manifold.
* `FurtherTheorems.GraphHQFT.UprightGraph.Stubs.beads`: the coupons on them.
-/

open Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FurtherTheory.GraphHQFT (IsThick)
open FurtherTheory.GraphHQFT.RibbonGraph (level_mem portPlace_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V W : HQFT.Cobordism.{0} 2}

/-- **Ends of arcs that come from another manifold**: an embedding carries each arc of `Γ₁` to a
part of an arc of `Γ` at an end on the boundary, and there is nothing else of `Γ` in the image. -/
structure Stubs (Γ₁ : UprightGraph V) (Γ : UprightGraph W) where
  /-- The embedding. -/
  map : V.W → W.W
  contMDiff_map : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ map
  injective_map : Injective map
  isPreserving_map : V.orientation.IsPreserving W.orientation map
  /-- The arc that contains the image of an arc. -/
  arc : Γ₁.Arc → Γ.Arc
  injective_arc : Injective arc
  /-- The end on the boundary. -/
  tip : Γ₁.Arc → Bool
  notMem_range : ∀ a, arc a ∉ range (Γ.leg !tip a)
  mem_range : ∀ a, arc a ∈ range (Γ.leg (tip a))
  /-- The height of the image. -/
  height : Γ₁.Arc → ℝ → ℝ
  contDiff_height : ∀ a, ContDiff ℝ ∞ (height a)
  deriv_height_pos : ∀ a t, 0 < deriv (height a) t
  height_tip : ∀ a, height a (level (tip a)) = level (tip a)
  height_lt : ∀ a, inward (tip a) (height a (level !tip a)) < 1 / 2
  map_arc : ∀ a, ∀ p ∈ box, map (Γ₁.arc a p) = Γ.arc (arc a) (lift (height a) p)
  exists_of_map_eq : ∀ v r, ∀ p ∈ box, map v = Γ.arc r p → ∃ a, arc a = r ∧ v ∈ Γ₁.arc a '' box
  map_notMem : ∀ v c, map v ∉ Γ.coupon c '' box

namespace Stubs

variable {Γ₁ : UprightGraph V} {Γ : UprightGraph W} (S : Stubs Γ₁ Γ)

theorem strictMono_height (a : Γ₁.Arc) : StrictMono (S.height a) :=
  strictMono_of_deriv_pos (S.deriv_height_pos a)

theorem height_mem (a : Γ₁.Arc) {t : ℝ} (ht : inward (S.tip a) t ∈ Ioc (0 : ℝ) 1) :
    inward (S.tip a) (S.height a t) ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hm := S.strictMono_height a
  have h₁ := S.height_tip a
  have h₂ := S.height_lt a
  cases h : S.tip a <;> rw [h] at ht h₁ h₂
  · have h₁ : S.height a 0 = 0 := h₁
    exact ⟨h₁.symm.trans_lt (hm ht.1), (hm.monotone ht.2).trans_lt h₂⟩
  · obtain ⟨ht₀, ht₁⟩ : 0 < 1 - t ∧ 1 - t ≤ 1 := ht
    have h₁ : S.height a 1 = 1 := h₁
    have h₂ : 1 - S.height a 0 < 1 / 2 := h₂
    have h₃ := hm (sub_pos.1 ht₀)
    have h₄ := hm.monotone (show 0 ≤ t by linarith)
    constructor <;> simp only [inward, cond_true] <;> linarith

theorem height_mem_Icc (a : Γ₁.Arc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    S.height a t ∈ Icc (0 : ℝ) 1 := by
  by_cases h : t = level (S.tip a)
  · rw [h, S.height_tip]
    exact level_mem _
  · have h := S.height_mem a (t := t) (by
      cases e : S.tip a <;> rw [e] at h
      exacts [⟨ht.1.lt_of_ne' h, ht.2⟩, ⟨sub_pos.2 (ht.2.lt_of_ne h), sub_le_self _ ht.1⟩])
    cases e : S.tip a <;> rw [e] at h
    · exact ⟨h.1.le, h.2.le.trans (by norm_num)⟩
    · obtain ⟨h₀, h₁⟩ : 0 < 1 - S.height a t ∧ 1 - S.height a t < 1 / 2 := h
      constructor <;> linarith

/-- The part of an arc in the image. -/
theorem exists_of_arc_eq {v : V.W} {r : Γ.Arc} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : S.map v = Γ.arc r p) :
    ∃ a, S.arc a = r ∧ ∃ q ∈ box, Γ₁.arc a q = v ∧ p = lift (S.height a) q := by
  obtain ⟨a, rfl, q, hq, rfl⟩ := S.exists_of_map_eq v r p hp h
  exact ⟨a, rfl, q, hq, rfl, (Γ.isThick_arc _).injOn_box hp
    ⟨hq.1, S.height_mem_Icc a hq.2.1, hq.2.2⟩ (h.symm.trans (S.map_arc a q hq))⟩

variable (B : Γ₁.Beads)

/-- The ends near which there is a coupon. -/
def tips : Set (Γ.Arc × Bool) :=
  Prod.map S.arc id '' B.tips

/-- The coupons carried over. -/
def tipEquiv : B.tips ≃ S.tips B :=
  Equiv.Set.image _ B.tips (S.injective_arc.prodMap injective_id)

theorem tipEquiv_fst (i : B.tips) : (S.tipEquiv B i).1 = (S.arc i.1.1, i.1.2) :=
  rfl

variable {B} (hB : ∀ i ∈ B.tips, i.2 = S.tip i.1)

include hB in
theorem height_mem_tips (i : B.tips) (e : Bool) :
    inward i.1.2 (S.height i.1.1 (B.height i (level e))) ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h := B.height_mem i e
  rw [hB _ i.2] at h ⊢
  exact S.height_mem _ ⟨h.1, h.2.le.trans (by norm_num)⟩

/-- **The coupons on the ends of arcs** that are carried over. -/
def beads : Γ.Beads where
  tips := S.tips B
  coupon i := S.map ∘ B.coupon ((S.tipEquiv B).symm i)
  isThick i := (B.isThick _).comp isOpen_univ S.contMDiff_map.contMDiffOn
    (fun w _ => (HQFT.ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).2
      (S.isPreserving_map w)) S.injective_map.injOn fun _ _ => trivial
  height i := S.height ((S.tipEquiv B).symm i).1.1 ∘ B.height ((S.tipEquiv B).symm i)
  contDiff_height i := (S.contDiff_height _).comp (B.contDiff_height _)
  deriv_height_pos i t := by
    have h := ((S.contDiff_height ((S.tipEquiv B).symm i).1.1).differentiable (by simp)
      (B.height ((S.tipEquiv B).symm i) t)).hasDerivAt.comp t
        ((B.contDiff_height ((S.tipEquiv B).symm i)).differentiable (by simp) t).hasDerivAt
    rw [h.deriv]
    exact mul_pos (S.deriv_height_pos _ _) (B.deriv_height_pos _ _)
  height_mem i e := by
    obtain ⟨i, rfl⟩ := (S.tipEquiv B).surjective i
    rw [Equiv.symm_apply_apply]
    exact S.height_mem_tips hB i e
  coupon_eq i := by
    obtain ⟨i, rfl⟩ := (S.tipEquiv B).surjective i
    rw [Equiv.symm_apply_apply]
    obtain ⟨δ, hδ, h⟩ := B.coupon_eq i
    have hc := (B.contDiff_height i).continuous
    obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually_const_lt (B.height_mem_Ioo i false).1)
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually_lt_const (B.height_mem_Ioo i true).2)
    have hm := (B.strictMono_height i).monotone
    refine ⟨min δ (min δ₀ δ₁), by positivity, fun s hs z hz t ht => ?_⟩
    have m₁ := min_le_left δ (min δ₀ δ₁)
    have m₂ := (min_le_right δ (min δ₀ δ₁)).trans (min_le_left _ _)
    have m₃ := (min_le_right δ (min δ₀ δ₁)).trans (min_le_right _ _)
    refine (congrArg S.map (h s hs z hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).trans
      (S.map_arc _ _ ⟨hs, ⟨?_, ?_⟩, hz⟩)
    · rcases le_total 0 t with h | h
      · exact (B.height_mem_Ioo i false).1.le.trans (hm h)
      · exact (h₀ (by
          rw [Real.dist_eq, show level false = 0 from rfl, abs_lt]
          constructor <;> linarith [ht.1])).le
    · rcases le_total t 1 with h | h
      · exact (hm h).trans (B.height_mem_Ioo i true).2.le
      · exact (h₁ (by
          rw [Real.dist_eq, show level true = 1 from rfl, abs_lt]
          constructor <;> linarith [ht.2])).le
  disjoint i j h := by
    rw [image_comp, image_comp]
    exact (disjoint_image_iff S.injective_map).2
      (B.disjoint _ _ ((S.tipEquiv B).symm.injective.ne h))
  disjoint_coupon i c := disjoint_left.2 <| by
    rintro _ ⟨p, -, rfl⟩
    exact S.map_notMem _ c
  exists_of_arc_eq r i p hp q hq h := by
    obtain ⟨i, rfl⟩ := (S.tipEquiv B).surjective i
    rw [Equiv.symm_apply_apply] at h ⊢
    obtain ⟨a, rfl, p', hp', h', rfl⟩ := S.exists_of_arc_eq hp h.symm
    obtain ⟨rfl, t, ht, e⟩ := B.exists_of_arc_eq a i p' hp' q hq h'
    exact ⟨rfl, t, ht, congrArg (S.height _) e⟩

/-- The coupons on both graphs. -/
def beadEquiv : B.tips ≃ (S.beads hB).tips :=
  S.tipEquiv B

/-- The pieces of arcs in the image. -/
def piece : B.Piece → (S.beads hB).Piece :=
  Sum.map S.arc (S.beadEquiv hB)

theorem side_beadEquiv (i : B.tips) (top : Bool) :
    (S.beads hB).side (S.beadEquiv hB i) top = S.piece hB (B.side i top) := by
  unfold Beads.side
  by_cases h : i.1.2 = top
  · rw [if_pos h]
    exact if_pos h
  · rw [if_neg h]
    exact if_neg h

theorem base_piece (r : B.Piece) : (S.beads hB).base (S.piece hB r) = S.arc (B.base r) := by
  rcases r with r | i
  exacts [rfl, rfl]

theorem injective_piece : Injective (S.piece hB) :=
  S.injective_arc.sumMap (S.beadEquiv hB).injective

theorem neighbour_piece (r : B.Piece) (e : Bool) :
    (S.beads hB).neighbour (S.piece hB r) e = (B.neighbour r e).map (S.beadEquiv hB) := by
  refine Option.ext fun i => ?_
  obtain ⟨i, rfl⟩ := (S.beadEquiv hB).surjective i
  rw [(S.beads hB).neighbour_eq_some, side_beadEquiv, (S.injective_piece hB).eq_iff,
    ← B.neighbour_eq_some, Option.map_eq_some_iff]
  simp

theorem height_beadEquiv (i : B.tips) (t : ℝ) :
    (S.beads hB).height (S.beadEquiv hB i) t = S.height i.1.1 (B.height i t) :=
  congrArg (fun i : B.tips => S.height i.1.1 (B.height i t)) ((S.tipEquiv B).symm_apply_apply i)

theorem coupon_beadEquiv (i : B.tips) (p : ℝ × ℝ × ℝ) :
    (S.beads hB).coupon (S.beadEquiv hB i) p = S.map (B.coupon i p) :=
  congrArg (fun i : B.tips => S.map (B.coupon i p)) ((S.tipEquiv B).symm_apply_apply i)

/-- The ends of the pieces: both at a new coupon, or that in the larger graph further out. -/
theorem pieceHeight_piece (r : B.Piece) (e : Bool) :
    (S.beads hB).pieceHeight (S.piece hB r) (level e) =
      if B.neighbour r e = none then level e else
        S.height (B.base r) (B.pieceHeight r (level e)) := by
  split_ifs with h
  · exact (S.beads hB).pieceHeight_of_none (by rw [neighbour_piece, h]; rfl)
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
    obtain rfl := B.neighbour_eq_some.1 hi
    have h₁ := (S.beads hB).pieceHeight_side (S.beadEquiv hB i) !e
    have h₂ := B.pieceHeight_side i !e
    rw [Bool.not_not] at h₁ h₂
    rw [← side_beadEquiv, h₁, height_beadEquiv, h₂, B.base_side]

theorem map_arc_eq (r : B.Piece) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) {t : ℝ}
    (ht : (S.beads hB).pieceHeight (S.piece hB r) t =
      S.height (B.base r) (B.pieceHeight r p.2.1)) :
    S.map (B.arc r p) = (S.beads hB).arc (S.piece hB r) (p.1, t, p.2.2) := by
  refine (S.map_arc _ (lift (B.pieceHeight r) p)
    ⟨hp.1, B.pieceHeight_mem r hp.2.1, hp.2.2⟩).trans ?_
  show _ = Γ.arc ((S.beads hB).base (S.piece hB r)) (p.1, (S.beads hB).pieceHeight _ t, p.2.2)
  rw [ht, base_piece]
  rfl

/-- The embedding carries pieces of arcs into pieces of arcs. -/
theorem exists_map_arc (r : B.Piece) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
    S.map (B.arc r p) = (S.beads hB).arc (S.piece hB r) (p.1, t, p.2.2) := by
  have hm := (S.strictMono_height (B.base r)).monotone
  have hm' := (B.strictMono_pieceHeight r).monotone
  have hI := S.height_mem_Icc (B.base r) (B.pieceHeight_mem r hp.2.1)
  have h₀ : (S.beads hB).pieceHeight (S.piece hB r) (level false) ≤
      S.height (B.base r) (B.pieceHeight r p.2.1) := by
    rw [pieceHeight_piece]
    split_ifs
    exacts [hI.1, hm (hm' hp.2.1.1)]
  have h₁ : S.height (B.base r) (B.pieceHeight r p.2.1) ≤
      (S.beads hB).pieceHeight (S.piece hB r) (level true) := by
    rw [pieceHeight_piece]
    split_ifs
    exacts [hI.2, hm (hm' hp.2.1.2)]
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one
    ((S.beads hB).contDiff_pieceHeight (S.piece hB r)).continuous.continuousOn ⟨h₀, h₁⟩
  exact ⟨t, ht, S.map_arc_eq hB r hp e⟩

/-- The ends on the boundary go to ends. -/
theorem map_end (r : B.Piece) {e : Bool}
    (he : S.piece hB r ∉ range ((S.beads hB).leg !e)) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : S.map (B.arc r (s, level e, z)) =
      (S.beads hB).arc (S.piece hB r) (s, level e, z) := by
  rw [(S.beads hB).mem_range_leg, not_or, not_not, base_piece, neighbour_piece,
    Option.map_eq_none_iff] at he
  refine S.map_arc_eq hB r ⟨hs, level_mem e, hz⟩ ?_
  have ht : e = S.tip (B.base r) := by
    by_contra h
    exact he.1 ((Bool.not_eq.2 h).symm ▸ S.mem_range _)
  rw [pieceHeight_piece, if_pos he.2, B.pieceHeight_of_none he.2, ht, S.height_tip]

end Stubs

end FurtherTheorems.GraphHQFT.UprightGraph

end
