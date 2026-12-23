/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.Lemmas.FurtherTheory.GraphHQFT.CompositeIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Boundary
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheory.GraphHQFT.PasteMaps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Incidence
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingWitness

/-!
# The points of both parts of a composite

The graphs of two cobordisms that are glued are contained in that of the composite, which has only
the inserted coupons besides.  The maps off these graphs are put together to a map off both.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.thin_subset`: both graphs are kept.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.block_mem_thin`: both graphs across a strip.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.exists_map`: the map off both graphs.
-/

open Set Topology CategoryTheory TensorCat RibbonGraphB HQFT
open scoped Manifold unitInterval

noncomputable section

universe w w' v' v u

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The middle line of the box. -/
abbrev middle : Set (ℝ × ℝ × ℝ) :=
  {1 / 2} ×ˢ Icc 0 1 ×ˢ {0}

theorem mem_middle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ middle :=
  ⟨rfl, ht, rfl⟩

/-- With one arc on each base the half-sectors of a coupon are on the two sides of its middle
line. -/
theorem Sectors.map_fst_eq_half_iff {n : Bool → ℕ} (S : Sectors n) (hn : ∀ top, n top = 1)
    (b : Port n × Bool) {p : ℝ × ℝ} (hp : p ∈ unitSquare) : (S.map b p).1 = 1 / 2 ↔ p.2 = 0 := by
  have harm : ∀ b, ∀ x ∈ Icc (0 : ℝ) 1, S.map b (x, 0) =
      (1 / 2, AffineMap.lineMap (1 / 2) (level b.1.1) x) := fun b x hx => by
    have hi : (b.1.2 : ℕ) = 0 := by have := b.1.2.2; have := hn b.1.1; omega
    rw [S.map_arm b x hx]
    norm_num [portPlace, hn, hi, AffineMap.lineMap_apply]
  constructor
  · intro h
    have hq := (S.mapsTo b hp).2
    obtain ⟨top, x, hx, e⟩ : ∃ top, ∃ x ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap (1 / 2) (level top) x = (S.map b p).2 := by
      rcases le_total (S.map b p).2 (1 / 2) with h | h
      · refine ⟨false, 1 - 2 * (S.map b p).2, ⟨by linarith, by linarith [hq.1]⟩, ?_⟩
        simp only [AffineMap.lineMap_apply, level]
        norm_num
        ring
      · refine ⟨true, 2 * (S.map b p).2 - 1, ⟨by linarith, by linarith [hq.2]⟩, ?_⟩
        simp only [AffineMap.lineMap_apply, level]
        norm_num
        ring
    let b' : Port n × Bool := (⟨top, 0, by rw [hn]; norm_num⟩, false)
    have h' : S.map b p = S.map b' (x, 0) := by
      rw [harm b' x hx, e]
      exact Prod.ext h rfl
    rcases S.eq_cases b b' p hp (x, 0) ⟨hx, by norm_num⟩ h' with
      ⟨-, rfl⟩ | ⟨h, -, -⟩ | ⟨-, rfl, -⟩ | ⟨rfl, -⟩
    exacts [rfl, h, rfl, rfl]
  · obtain ⟨x, y⟩ := p
    rintro (rfl : y = 0)
    rw [harm b x hp.1]

section Part

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {g : P.mapClass.Rep}
  {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : GGraph.IsPart g h j arc coupon)

include F

/-- An end of an arc is kept unless it is in a part of the boundary that is carried inside. -/
theorem GGraph.IsPart.tip_eq (r : Fin P.graph.arcs) (e : Bool) :
    Q.graph.tip (arc r, e) = j (P.graph.tip (r, e)) ∨
      P.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
        j (P.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior Q.space.W := by
  obtain ⟨t, -, ht, rfl | ⟨e', hP, hQ, he, -⟩⟩ := F.2.2.1 r (1 / 2, level e, 0)
    (RibbonGraph.line_subset (mem_middle (RibbonGraph.level_mem e)))
  · exact .inl ht
  · obtain rfl : e' = e := by
      cases e <;> cases e' <;> first | rfl | norm_num [level, abs_lt] at he
    exact .inr ⟨hP, hQ⟩

/-- The image of an arc is contained in a set with its shortened image if this ends in the same
points or in coupons whose middle lines run along the arc. -/
theorem GGraph.IsPart.image_arc_subset (hj : IsClosedEmbedding j) {r : Fin P.graph.arcs}
    {T : Set Q.space.W} (hT : Q.graph.arc (arc r) '' middle ⊆ T)
    (H : ∀ e, Q.graph.tip (arc r, e) = j (P.graph.tip (r, e)) ∨ ∃ c top,
      Q.graph.legs c top = [(arc r, e)] ∧ Q.graph.coupon c '' middle ⊆ T ∧
        Q.graph.coupon c (1 / 2, 1 / 2, 0) = j (P.graph.tip (r, e)) ∧
          ∀ t ∈ uIcc (1 / 2) (level top), ∃ t' ∈ Icc (0 : ℝ) 1,
            Q.graph.coupon c (1 / 2, t, 0) = j (P.graph.arc r (1 / 2, t', 0))) :
    j '' (P.graph.arc r '' middle) ⊆ T := by
  have hb : ∀ t : I, ((1 / 2, (t : ℝ), 0) : ℝ × ℝ × ℝ) ∈ box := fun t =>
    RibbonGraph.line_subset (mem_middle t.2)
  let l : I → Q.space.W := fun t => j (P.graph.arc r (1 / 2, t, 0))
  have hl : IsClosedEmbedding l := by
    refine Continuous.isClosedEmbedding (hj.continuous.comp
      ((P.graph.continuousOn_thick (.inl r)).comp_continuous (by fun_prop) hb))
      fun t t' h => Subtype.ext ?_
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (P.graph.injOn_thick (.inl r) (hb t) (hb t') (hj.injective h))
  have h₀ : Q.graph.arc (arc r) '' middle ⊆ range l := by
    rintro _ ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩
    obtain ⟨t', ht', h, -⟩ := F.2.2.1 r _ (RibbonGraph.line_subset (mem_middle ht))
    exact ⟨⟨t', ht'⟩, h.symm⟩
  -- the pieces of the arc between the ends of both arcs
  have hS : ∀ e, ∃ S ⊆ T, S ⊆ range l ∧ _root_.IsPreconnected S ∧
      Q.graph.tip (arc r, e) ∈ S ∧ j (P.graph.tip (r, e)) ∈ S := by
    intro e
    obtain h | ⟨c, top, hc, hc', h, hm⟩ := H e
    · have he := mem_image_of_mem (Q.graph.arc (arc r)) (mem_middle (RibbonGraph.level_mem e))
      exact ⟨{Q.graph.tip (arc r, e)}, singleton_subset_iff.2 (hT he),
        singleton_subset_iff.2 (h₀ he), isPreconnected_singleton, rfl, h.symm⟩
    · have hu : uIcc (1 / 2) (level top) ⊆ Icc (0 : ℝ) 1 :=
        uIcc_subset_Icc (by norm_num) (RibbonGraph.level_mem top)
      refine ⟨(fun t => Q.graph.coupon c (1 / 2, t, 0)) '' uIcc (1 / 2) (level top), ?_, ?_,
        isPreconnected_uIcc.image _ ((Q.graph.continuousOn_thick (.inr c)).comp (by fun_prop)
          fun t ht => RibbonGraph.line_subset (mem_middle (hu ht))), ⟨_, right_mem_uIcc, ?_⟩,
            ⟨_, left_mem_uIcc, h⟩⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact hc' (mem_image_of_mem _ (mem_middle (hu ht)))
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨t', ht', h'⟩ := hm t ht
        exact ⟨⟨t', ht'⟩, h'.symm⟩
      · exact (Q.graph.end_eq_coupon hc (by norm_num)).symm
  choose S hST hSl hSc hS₀ hS₁ using hS
  let K : Set Q.space.W := Q.graph.arc (arc r) '' middle ∪ S false ∪ S true
  have hK : _root_.IsPreconnected K := by
    have ht : ∀ e, Q.graph.tip (arc r, e) ∈ Q.graph.arc (arc r) '' middle := fun e =>
      mem_image_of_mem _ (mem_middle (RibbonGraph.level_mem e))
    have hm : _root_.IsPreconnected middle :=
      isPreconnected_singleton.prod (isPreconnected_Icc.prod isPreconnected_singleton)
    exact ((hm.image _ ((Q.graph.continuousOn_thick (.inl (arc r))).mono
      RibbonGraph.line_subset)).union _ (ht false) (hS₀ false) (hSc false)).union _ (.inl (ht true))
        (hS₀ true) (hSc true)
  have hKl : K ⊆ range l := union_subset (union_subset h₀ (hSl _)) (hSl _)
  have hp : _root_.IsPreconnected (l ⁻¹' K) := hl.isInducing.isPreconnected_image.1
    (by rwa [image_preimage_eq_of_subset hKl])
  rintro _ ⟨_, ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩, rfl⟩
  have hc : l ⟨t, ht⟩ ∈ K := hp.Icc_subset (a := 0) (b := 1) (.inl (.inr (hS₁ false)))
    (.inr (hS₁ true)) ⟨ht.1, ht.2⟩
  exact union_subset (union_subset hT (hST _)) (hST _) hc

end Part

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {P' : ColouredCobordism M N}
  {Q : ColouredCobordism L N}

namespace ColouredCobordism.Composite

variable (D : P.Composite P' Q)

/-- The points of both parts of a composite: those of the graph, where the inserted coupons are
replaced by their middle lines. -/
def thin : Set Q.space.W :=
  D.j₀ '' P.graph.support ∪ D.j₁ '' P'.graph.support

/-- The middle line of an inserted coupon runs along the arcs of both parts. -/
theorem exists_coupon_eq (a : M.marks) :
    (∀ t ∈ uIcc (1 / 2) (level false), ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.coupon (D.junction a).coupon (1 / 2, t, 0) =
        D.j₀ (P.graph.arc (P.target.tip a).1 (1 / 2, t', 0))) ∧
    ∀ t ∈ uIcc (1 / 2) (level true), ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.coupon (D.junction a).coupon (1 / 2, t, 0) =
        D.j₁ (P'.graph.arc (P'.source.tip a).1 (1 / 2, t', 0)) := by
  constructor
  · intro t ht
    rw [uIcc_comm, uIcc_of_le (by norm_num [level])] at ht
    obtain ⟨t', ht', h, -⟩ := (D.junction a).bottom_eq t ht
    exact ⟨t', ht', h⟩
  · intro t ht
    rw [uIcc_of_le (by norm_num [level])] at ht
    obtain ⟨t', ht', h, -⟩ := (D.junction a).top_eq t ht
    exact ⟨t', ht', h⟩

/-- The middle of an inserted coupon is the marked point. -/
theorem coupon_mid_eq (a : M.marks) :
    Q.graph.coupon (D.junction a).coupon (1 / 2, 1 / 2, 0) = D.j₀ (P.graph.tip (P.target.tip a)) ∧
    Q.graph.coupon (D.junction a).coupon (1 / 2, 1 / 2, 0) =
      D.j₁ (P'.graph.tip (P'.source.tip a)) := by
  have h := (D.junction a).coupon_mid
  exact ⟨h.trans (congrArg D.j₀ (P.target.toFun_mark a)),
    h.trans ((D.glue_apply _).trans (congrArg D.j₁ (P'.source.toFun_mark a)))⟩

/-- The points of both parts are those of arcs of the composite, of the coupons of both parts and of
the middle lines of the inserted coupons. -/
theorem thin_subset_of {T : Set Q.space.W} (h₁ : ∀ r, Q.graph.arc r '' middle ⊆ T)
    (h₂ : ∀ a, Q.graph.coupon (D.junction a).coupon '' middle ⊆ T)
    (h₃ : ∀ c, Q.graph.coupon (Sum.elim D.part₀.coupon D.part₁.coupon c) ''
      (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ T) : D.thin ⊆ T := by
  have hb : ∀ w ∈ (𝓡∂ (2 + 1)).boundary Q.space.W, w ∉ (𝓡∂ (2 + 1)).interior Q.space.W :=
    fun w h h' => disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary h' h
  refine union_subset ?_ ?_
  · rintro _ ⟨w, h | h, rfl⟩ <;> obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
    · exact h₃ (.inl c) ⟨q, hq, D.part₀.isPart.2.1 c (RibbonGraph.square_subset hq)⟩
    refine D.part₀.isPart.image_arc_subset D.isClosedEmbedding₀ (h₁ _) (fun e => ?_)
      (mem_image_of_mem _ (mem_image_of_mem _ hq))
    refine (D.part₀.isPart.tip_eq c e).imp id fun ⟨hP, hQ⟩ => ?_
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := P.range_union.symm.subset hP
    · refine (hb _ ?_ hQ).elim
      rw [← hm, ← D.source_eq.1]
      exact Q.source.mem_boundary _
    · obtain ⟨a, ha⟩ := P.target.exists_tip_eq hm
      have hl := (D.junction a).legs_bottom
      have hc := (D.exists_coupon_eq a).1
      have hm := (D.coupon_mid_eq a).1
      rw [ha] at hl hc hm
      exact ⟨_, _, hl, h₂ a, hm, hc⟩
  · rintro _ ⟨w, h | h, rfl⟩ <;> obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
    · exact h₃ (.inr c) ⟨q, hq, D.part₁.isPart.2.1 c (RibbonGraph.square_subset hq)⟩
    refine D.part₁.isPart.image_arc_subset D.isClosedEmbedding₁ (h₁ _) (fun e => ?_)
      (mem_image_of_mem _ (mem_image_of_mem _ hq))
    refine (D.part₁.isPart.tip_eq c e).imp id fun ⟨hP, hQ⟩ => ?_
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := P'.range_union.symm.subset hP
    · obtain ⟨a, ha⟩ := P'.source.exists_tip_eq hm
      have hl := (D.junction a).legs_top
      have hc := (D.exists_coupon_eq a).2
      have hm := (D.coupon_mid_eq a).2
      rw [ha] at hl hc hm
      exact ⟨_, _, hl, h₂ a, hm, hc⟩
    · refine (hb _ ?_ hQ).elim
      rw [← hm, ← D.target_eq.1]
      exact Q.target.mem_boundary _

/-- The points of both parts are points of the graph. -/
theorem thin_subset : D.thin ⊆ Q.graph.support := by
  refine D.thin_subset_of ?_ ?_ ?_ <;> rintro _ _ ⟨q, hq, rfl⟩
  · exact .inr (mem_iUnion.2 ⟨_, q, hq, rfl⟩)
  · exact .inl (mem_iUnion.2 ⟨_, q, ⟨(RibbonGraph.line_subset hq).1, hq.2⟩, rfl⟩)
  · exact .inl (mem_iUnion.2 ⟨_, q, hq, rfl⟩)

theorem arc_subset_thin (r : Fin Q.graph.arcs) : Q.graph.arc r '' middle ⊆ D.thin := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r | r, rfl⟩ := D.bijective_arc.2 r
  · obtain ⟨t, ht, h, -⟩ := D.part₀.isPart.2.2.1 r q (RibbonGraph.line_subset hq)
    exact .inl ⟨_, .inr (mem_iUnion.2 ⟨r, (q.1, t, q.2.2), ⟨hq.1, ht, hq.2.2⟩, rfl⟩), h.symm⟩
  · obtain ⟨t, ht, h, -⟩ := D.part₁.isPart.2.2.1 r q (RibbonGraph.line_subset hq)
    exact .inr ⟨_, .inr (mem_iUnion.2 ⟨r, (q.1, t, q.2.2), ⟨hq.1, ht, hq.2.2⟩, rfl⟩), h.symm⟩

theorem coupon_subset_thin (c : Fin P.graph.coupons ⊕ Fin P'.graph.coupons) :
    Q.graph.coupon (Sum.elim D.part₀.coupon D.part₁.coupon c) '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆
      D.thin := by
  rintro _ ⟨q, hq, rfl⟩
  cases c with
  | inl c => exact .inl ⟨_, .inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩),
      (D.part₀.isPart.2.1 c (RibbonGraph.square_subset hq)).symm⟩
  | inr c => exact .inr ⟨_, .inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩),
      (D.part₁.isPart.2.1 c (RibbonGraph.square_subset hq)).symm⟩

/-- Of an inserted coupon only the middle line is in the parts. -/
theorem coupon_mem_thin (a : M.marks) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    Q.graph.coupon (D.junction a).coupon q ∈ D.thin ↔ q ∈ middle := by
  have hb := @RibbonGraph.line_subset
  constructor
  · intro h
    have hd : ∀ {c p}, p ∈ box → Q.graph.coupon c p = Q.graph.coupon (D.junction a).coupon q →
        c = (D.junction a).coupon ∧ p = q := fun {c p} hp h => by
      obtain rfl : c = (D.junction a).coupon := by_contra fun hc =>
        (Q.graph.coupon_disjoint _ _ hc).ne_of_mem (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) h
      exact ⟨rfl, Q.graph.injOn_thick (.inr (D.junction a).coupon) hp hq h⟩
    refine D.thin_subset_of (T := {w | w = Q.graph.coupon (D.junction a).coupon q → q ∈ middle})
      ?_ ?_ ?_ h rfl
    · rintro r _ ⟨p, hp, rfl⟩ h
      obtain ⟨e, top, hl, he⟩ := Q.graph.arc_coupon _ _ p (hb hp) q hq h
      have hl : Q.graph.legs (D.junction a).coupon top = [(r, e)] := by
        cases top
        · rw [(D.junction a).legs_bottom] at hl ⊢
          rw [List.mem_singleton.1 hl]
        · rw [(D.junction a).legs_top] at hl ⊢
          rw [List.mem_singleton.1 hl]
      have h' := Q.graph.end_eq_coupon hl (z := 0) (by norm_num)
      obtain ⟨s, t, z⟩ := p
      obtain ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩ := hp
      obtain rfl : t = level e := he
      obtain ⟨-, rfl⟩ := hd (hb (mem_middle (RibbonGraph.level_mem top))) (h'.symm.trans h)
      exact mem_middle (RibbonGraph.level_mem top)
    · rintro a' _ ⟨p, hp, rfl⟩ h
      exact (hd (hb hp) h).2 ▸ hp
    · rintro c _ ⟨p, hp, rfl⟩ h
      have := (hd (RibbonGraph.square_subset hp) h).1
      cases D.bijective_coupon.1 (a₁ := .inr c) (a₂ := .inl a) this
  · intro h
    obtain ⟨s, t, z⟩ := q
    obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := h
    rcases le_total t (1 / 2) with h | h
    · obtain ⟨t', ht', h, -⟩ := (D.junction a).bottom_eq t ⟨ht.1, h⟩
      exact .inl ⟨_, .inr (mem_iUnion.2 ⟨_, _, mem_middle ht', rfl⟩), h.symm⟩
    · obtain ⟨t', ht', h, -⟩ := (D.junction a).top_eq t ⟨h, ht.2⟩
      exact .inr ⟨_, .inr (mem_iUnion.2 ⟨_, _, mem_middle ht', rfl⟩), h.symm⟩

/-- In every half-plane across the strips the points of both parts are the line in the middle or the
point on the strip. -/
theorem block_mem_thin (a : Q.graph.Flank) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, RibbonGraph.block a (s, u) ∈ D.thin ↔ u.2 = 0) ∨
      ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, RibbonGraph.block a (s, u) ∈ D.thin ↔ u = 0 := by
  rcases RibbonGraph.plane_cases a hs with ⟨s', hs', h, h'⟩ | ⟨l, s', hs', h⟩
  · refine .inr fun u hu => ?_
    have hm := RibbonGraph.armBlock_mem_support a ⟨hs', hu⟩ fun c hc => h' u hu c (h u hu ▸ hc)
    have hu' := RibbonGraph.arm_mem_box a (p := (s', u)) ⟨hs', hu⟩
    rw [h u hu]
    refine ⟨fun h => hm.1 (D.thin_subset h), ?_⟩
    rintro rfl
    refine D.arc_subset_thin a.1.1 ⟨_, ⟨?_, hu'.2.1, ?_⟩, rfl⟩ <;> simp
  · have hq := fun u hu =>
      RibbonGraph.seat_mem l.sectors (l.2, a.2 != l.2.1) (p := (s', u)) ⟨hs', hu⟩
    obtain ⟨c | c, hc⟩ := D.bijective_coupon.2 l.1
    · refine .inr fun u hu => ?_
      replace hc : (D.junction c).coupon = l.1 := hc
      have hn : ∀ top, (Q.graph.legs l.1 top).length = 1 := by
        rw [← hc]
        rintro (_ | _)
        exacts [congrArg List.length (D.junction c).legs_bottom,
          congrArg List.length (D.junction c).legs_top]
      have hm := D.coupon_mem_thin c (hq u hu).2
      have hl := l.sectors.map_fst_eq_half_iff hn (l.2, a.2 != l.2.1) (hq u hu).1
      rw [hc] at hm
      rw [h u hu]
      refine hm.trans ⟨fun h => Prod.ext (hl.1 h.1) h.2.2, ?_⟩
      rintro rfl
      exact ⟨hl.2 rfl, (hq _ hu).2.2.1, rfl⟩
    · refine .inl fun u hu => ?_
      rw [h u hu]
      exact ⟨fun h => (RibbonGraph.coupon_mem_support_iff l.1 (hq u hu).2).1 (D.thin_subset h),
        fun h₀ => D.coupon_subset_thin c ⟨_, ⟨(hq u hu).2.1, (hq u hu).2.2.1, h₀⟩,
          congrArg (Q.graph.coupon · _) hc⟩⟩

/-- **The map that is put together** from maps in the classes of both parts, if these are homotopic
to those of the composite by homotopies that agree on the surface between the parts.  So are these
homotopies. -/
theorem exists_map {g : P.mapClass.Rep} {g' : P'.mapClass.Rep}
    (H : D.part₀.map.1.1.HomotopyRel g.1.1 (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)))
    (H' : D.part₁.map.1.1.HomotopyRel g'.1.1
      (Subtype.val ⁻¹' (boundaryPoints P'.space ∪ P'.points)))
    (h : ∀ t (w : ↥P.graph.supportᶜ) (w' : ↥P'.graph.supportᶜ),
      D.j₀ (w : P.space.W) = D.j₁ (w' : P'.space.W) → H (t, w) = H' (t, w')) :
    ∃ (f : C(↥D.thinᶜ, X)) (e : Q.mapClass.Rep) (K : D.gluedMap.1.1.HomotopyRel e.1.1
        (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points))),
      (∀ (w : ↥P.graph.supportᶜ) (w' : ↥D.thinᶜ),
        (w' : Q.space.W) = D.j₀ (w : P.space.W) → f w' = g.1.1 w) ∧
      (∀ (w : ↥P'.graph.supportᶜ) (w' : ↥D.thinᶜ),
        (w' : Q.space.W) = D.j₁ (w : P'.space.W) → f w' = g'.1.1 w) ∧
      (∀ (w : ↥Q.graph.supportᶜ) (w' : ↥D.thinᶜ), (w' : Q.space.W) = w → e.1.1 w = f w') ∧
      (∀ t (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ),
        (w' : Q.space.W) = D.j₀ (w : P.space.W) → K (t, w') = H (t, w)) ∧
      ∀ t (w : ↥P'.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ),
        (w' : Q.space.W) = D.j₁ (w : P'.space.W) → K (t, w') = H' (t, w) := by
  have hA : ∀ a, D.j₀ a ∈ D.thinᶜ → a ∈ P.graph.supportᶜ := fun a ha h => ha (.inl ⟨a, h, rfl⟩)
  have hB : ∀ b, D.j₁ b ∈ D.thinᶜ → b ∈ P'.graph.supportᶜ := fun b hb h => hb (.inr ⟨b, h, rfl⟩)
  have hA' : ∀ a, D.j₀ a ∈ Q.graph.supportᶜ → a ∈ P.graph.supportᶜ := fun a ha =>
    hA a fun h => ha (D.thin_subset h)
  have hB' : ∀ b, D.j₁ b ∈ Q.graph.supportᶜ → b ∈ P'.graph.supportᶜ := fun b hb =>
    hB b fun h => hb (D.thin_subset h)
  obtain ⟨f, hf₀, hf₁⟩ := FieldTheoryResults.HQFTUnique.exists_continuousMap_on_of_cover
    D.isClosedEmbedding₀ D.isClosedEmbedding₁ D.range_union D.thinᶜ
    (g.1.1.comp ⟨fun a => ⟨a.1, hA a.1 a.2⟩, by fun_prop⟩)
    (g'.1.1.comp ⟨fun b => ⟨b.1, hB b.1 b.2⟩, by fun_prop⟩) fun p q e =>
      (H.apply_one _).symm.trans ((h 1 _ _ e).trans (H'.apply_one _))
  obtain ⟨f', K, h₀, h₁⟩ := exists_paste D.isClosedEmbedding₀ D.isClosedEmbedding₁ D.range_union
    hA' hB' H.toHomotopy.toContinuousMap H'.toHomotopy.toContinuousMap h (f := D.gluedMap.1.1)
    (fun a z e => (H.apply_zero a).trans (D.part₀.isPart.2.2.2 a z e).symm)
    (fun b z e => (H'.apply_zero b).trans (D.part₁.isPart.2.2.2 b z e).symm)
  have hb : boundaryPoints Q.space ∪ Q.points ⊆ D.j₀ '' (boundaryPoints P.space ∪ P.points) ∪
      D.j₁ '' (boundaryPoints P'.space ∪ P'.points) := by
    obtain ⟨p, hp, hp'⟩ := D.points_eq
    rw [hp']
    rintro _ (h | (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | h)
    · exact (ColouredXGraph.boundaryPoints_subset_of_gluing D.toManifoldGluing h).imp
        (image_mono subset_union_left ·) (image_mono subset_union_left ·)
    · exact .inl ⟨q, .inr hq, rfl⟩
    · exact .inr ⟨q, .inr hq, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := hp h
      exact .inl ⟨_, .inl (P.target.toFun_mem_boundaryPoints hm), rfl⟩
  let K' : D.gluedMap.1.1.HomotopyRel f' (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) :=
    ⟨K, fun t z hz => by
      rcases hb hz with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
      · have ha' := hA' a (e.symm ▸ z.2)
        exact (h₀ t ⟨a, ha'⟩ z e.symm).trans
          ((H.eq_fst t ha).trans (D.part₀.isPart.2.2.2 ⟨a, ha'⟩ z e.symm).symm)
      · have hb' := hB' b (e.symm ▸ z.2)
        exact (h₁ t ⟨b, hb'⟩ z e.symm).trans
          ((H'.eq_fst t hb).trans (D.part₁.isPart.2.2.2 ⟨b, hb'⟩ z e.symm).symm)⟩
  have hf₀' : ∀ (w : ↥P.graph.supportᶜ) (w' : ↥D.thinᶜ), (w' : Q.space.W) = D.j₀ w.1 →
      f w' = g.1.1 w := by
    rintro w ⟨_, hw⟩ rfl
    exact hf₀ ⟨w.1, hw⟩
  have hf₁' : ∀ (w : ↥P'.graph.supportᶜ) (w' : ↥D.thinᶜ), (w' : Q.space.W) = D.j₁ w.1 →
      f w' = g'.1.1 w := by
    rintro w ⟨_, hw⟩ rfl
    exact hf₁ ⟨w.1, hw⟩
  refine ⟨f, GGraph.movedRep D.gluedMap K' subset_rfl, K', hf₀', hf₁', fun w w' hw => ?_, h₀, h₁⟩
  refine (K.apply_one w).symm.trans ?_
  rcases (D.range_union.symm ▸ mem_univ w.1 : w.1 ∈ range D.j₀ ∪ range D.j₁) with ⟨a, ha⟩ | ⟨b, hb⟩
  · have ha' := hA' a (ha.symm ▸ w.2)
    exact (h₀ 1 ⟨a, ha'⟩ w ha.symm).trans
      ((H.apply_one _).trans (hf₀' ⟨a, ha'⟩ w' (hw.trans ha.symm)).symm)
  · have hb' := hB' b (hb.symm ▸ w.2)
    exact (h₁ 1 ⟨b, hb'⟩ w hb.symm).trans
      ((H'.apply_one _).trans (hf₁' ⟨b, hb'⟩ w' (hw.trans hb.symm)).symm)

end ColouredCobordism.Composite

end FurtherTheory.GraphHQFT

end
