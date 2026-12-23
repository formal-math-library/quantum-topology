/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bisection
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.RunsOn

/-!
# Refinements with beads among their coupons

An upright graph has a bead on every arc.  A refinement of this graph that has the beads among its
coupons refines the graph with the beads.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Bisection.exists_refinement`
-/

open Set Function RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph.Bisection

open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (F : Γ'.Refinement Γ j) (B : Γ.Bisection)

theorem isPreconnected_box : IsPreconnected box :=
  ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).isPreconnected

include F in
/-- A connected set on the pieces of an arc is on one of them. -/
theorem exists_side {r : Γ.Arc} {K : Set W.W} (hK : IsPreconnected K)
    (h : ∀ w ∈ K, ∃ e, w ∈ j '' (B.piece (r, e) '' box)) :
    ∃ e, K ⊆ j '' (B.piece (r, e) '' box) := by
  have hc : ∀ e, IsClosed (j '' (B.piece (r, e) '' box)) := fun e =>
    ((isCompact_box.image_of_continuousOn (B.graph.continuousOn_arc (r, e))).image
      F.continuous).isClosed
  refine Bool.exists_bool.2 (isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (hc false)
    (hc true) (fun w hw => Bool.exists_bool.1 (h w hw)) ?_)
  have hd : Disjoint (B.piece (r, false) '' box) (B.piece (r, true) '' box) :=
    B.piece_disjoint (by simp)
  rw [← image_inter F.injective, hd.inter_eq, image_empty, inter_empty]

variable {k : Γ.Arc → Γ'.Coupon} (hk : ∀ r, EqOn (Γ'.coupon (k r)) (j ∘ B.bead r) box)

include hk

theorem notMem_range (r : Γ.Arc) : k r ∉ range F.coupon := by
  rintro ⟨c, hc⟩
  have hb : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
  have h := F.coupon_eq c hb
  rw [hc] at h
  exact (B.disjoint_coupon r c).ne_of_mem (mem_image_of_mem _ hb) (mem_image_of_mem _ hb)
    (F.injective ((hk r hb).symm.trans h))

/-- The coupons of the graph with the beads in the refinement. -/
theorem size_elim (c : Γ.Coupon ⊕ Γ.Arc) : Γ'.size (Sum.elim F.coupon k c) = B.graph.size c := by
  rcases c with c | r
  exacts [F.size_eq c, F.size_inserted _ (B.notMem_range F hk r)]

theorem coupon_elim (c : Γ.Coupon ⊕ Γ.Arc) :
    EqOn (Γ'.coupon (Sum.elim F.coupon k c)) (j ∘ B.graph.coupon c) box := by
  rcases c with c | r
  exacts [F.coupon_eq c, hk r]

/-- An attached end of an arc of the refinement is that of a piece. -/
theorem leg_elim (top : Bool) (c : Γ.Coupon ⊕ Γ.Arc) (i : Fin (Γ'.size (Sum.elim F.coupon k c)))
    {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ'.arc (Γ'.leg top ⟨Sum.elim F.coupon k c, i⟩) (s, level (!top), z) =
      j (B.graph.arc (B.graph.leg top ⟨c, i.cast (B.size_elim F hk c)⟩) (s, level (!top), z)) := by
  rw [Γ'.arc_level top _ hs hz, B.graph.arc_level top _ hs hz]
  refine Eq.trans ?_ (B.coupon_elim F hk c ⟨portPlace_mem _ hs, level_mem top, hz⟩)
  simp [B.size_elim F hk]

/-- An arc of the refinement runs on a piece. -/
theorem exists_arc_subset (r : Γ'.Arc) :
    ∃ e, Γ'.arc r '' box ⊆ j '' (B.piece (F.arc r, e) '' box) := by
  refine B.exists_side F (isPreconnected_box.image _ (Γ'.continuousOn_arc r)) ?_
  rintro _ ⟨⟨s, t, z⟩, hq, rfl⟩
  obtain ⟨t', ht', h⟩ := F.arc_eq r _ hq
  obtain ⟨e, u, hu, h'⟩ | ⟨u, hu, h'⟩ :=
    B.exists_arc_eq (F.arc r) (p := (s, t', z)) ⟨hq.1, ht', hq.2.2⟩
  · exact ⟨e, _, ⟨(s, u, z), ⟨hq.1, hu, hq.2.2⟩, h'⟩, h.symm⟩
  · have hb : (portPlace 1 0 s, u, z) ∈ box := ⟨portPlace_mem (0 : Fin 1) hq.1, hu, hq.2.2⟩
    obtain ⟨top, i, hi, rfl : t = _⟩ := Γ'.arc_coupon _ _ _ hq _ hb
      (h.trans ((congrArg j h').symm.trans (hk _ hb).symm))
    refine ⟨top, _, ⟨(s, level !top, z), hq, rfl⟩, ?_⟩
    exact (B.leg_elim F hk top (.inr (F.arc r)) i hq.1 hq.2.2).symm.trans
      (congrArg (fun r => Γ'.arc r (s, level !top, z)) hi)

/-- The piece on which an arc of the refinement runs. -/
def pieceOf (r : Γ'.Arc) : Γ.Piece :=
  (F.arc r, (B.exists_arc_subset F hk r).choose)

/-- An arc of the refinement runs on every piece that it meets. -/
theorem pieceOf_eq {r : Γ'.Arc} {x : Γ.Piece} {q : ℝ × ℝ × ℝ} (hq : q ∈ box)
    (h : Γ'.arc r q ∈ j '' (B.piece x '' box)) : B.pieceOf F hk r = x := by
  by_contra hx
  obtain ⟨_, h₁, e⟩ := h
  obtain ⟨_, h₂, e'⟩ := (B.exists_arc_subset F hk r).choose_spec (mem_image_of_mem _ hq)
  exact (B.piece_disjoint hx).ne_of_mem h₂ h₁ (F.injective (e'.trans e.symm))

omit hk in
include F in
/-- A point on a line of an arc and on a piece is on the line of the piece. -/
theorem exists_piece_eq {x : Γ.Piece} {s t z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) (h : j (Γ.arc x.1 (s, t, z)) ∈ j '' (B.piece x '' box)) :
    ∃ t' ∈ Icc (0 : ℝ) 1, j (Γ.arc x.1 (s, t, z)) = j (B.piece x (s, t', z)) := by
  obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ := h
  have h := (Γ.isThick_arc _).injOn_box (B.withHeight_mem x hp) ⟨hs, ht, hz⟩ (F.injective e)
  obtain ⟨rfl, -, rfl⟩ : p.1 = s ∧ B.heights x p = t ∧ p.2.2 = z := by simpa [withHeight] using h
  exact ⟨_, hp.2.1, e.symm⟩

omit B hk in
/-- The end of an arc at a new coupon. -/
theorem leg_inserted {c : Γ'.Coupon} (hc : c ∉ range F.coupon) (top : Bool) (i : Fin (Γ'.size c))
    {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ'.arc (Γ'.leg top ⟨c, i⟩) (s, level !top, z) =
      Γ'.coupon c (portPlace 1 0 s, level top, z) := by
  simpa using Portion.arc_level_eq (e := !top) (congrArg (Γ'.leg · ⟨c, i⟩) (Bool.not_not top))
    (F.size_inserted c hc) hs hz

/-- The middle third of another new coupon is on the piece of its arcs. -/
theorem coupon_mem {c : Γ'.Coupon} (hc : c ∉ range (Sum.elim F.coupon k)) (top : Bool)
    (i : Fin (Γ'.size c)) {s t z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : Γ'.coupon c (portPlace 1 0 s, t, z) ∈
      j '' (B.piece (B.pieceOf F hk (Γ'.leg top ⟨c, i⟩)) '' box) := by
  have hc' : c ∉ range F.coupon := fun ⟨a, ha⟩ => hc ⟨.inl a, ha⟩
  have hp : ∀ q ∈ box, (portPlace 1 0 q.1, q.2) ∈ box := fun q hq =>
    ⟨portPlace_mem (0 : Fin 1) hq.1, hq.2⟩
  obtain ⟨e, he⟩ := B.exists_side F (r := F.arc (Γ'.leg false ⟨c, i⟩)) (isPreconnected_box.image
    (fun q => Γ'.coupon c (portPlace 1 0 q.1, q.2)) ((Γ'.continuousOn_coupon c).comp
      (by unfold portPlace; fun_prop) hp)) <| by
    rintro _ ⟨⟨s, t, z⟩, hq, rfl⟩
    obtain ⟨t', ht', h⟩ := F.coupon_inserted c hc' i s hq.1 t hq.2.1 z hq.2.2
    obtain ⟨e, u, hu, h'⟩ | ⟨u, hu, h'⟩ :=
      B.exists_arc_eq (F.arc (Γ'.leg false ⟨c, i⟩)) (p := (s, t', z)) ⟨hq.1, ht', hq.2.2⟩
    · exact ⟨e, _, ⟨(s, u, z), ⟨hq.1, hu, hq.2.2⟩, h'⟩, h.symm⟩
    · have hb : (portPlace 1 0 s, u, z) ∈ box := ⟨portPlace_mem (0 : Fin 1) hq.1, hu, hq.2.2⟩
      refine ((Γ'.coupon_disjoint c (k (F.arc (Γ'.leg false ⟨c, i⟩))) ?_).ne_of_mem
        (mem_image_of_mem _ (hp _ hq)) (mem_image_of_mem _ hb)
          (h.trans ((congrArg j h').symm.trans (hk _ hb).symm))).elim
      exact fun h => hc ⟨.inr _, h.symm⟩
  have hx : B.pieceOf F hk (Γ'.leg top ⟨c, i⟩) = (F.arc (Γ'.leg false ⟨c, i⟩), e) := by
    have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hm' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    refine B.pieceOf_eq F hk (q := (1 / 2, level !top, 0)) ⟨hm, level_mem _, hm'⟩ ?_
    exact leg_inserted F hc' top i hm hm' ▸ he ⟨(1 / 2, level top, 0), ⟨hm, level_mem _, hm'⟩, rfl⟩
  exact hx ▸ he ⟨(s, t, z), ⟨hs, ht, hz⟩, rfl⟩

omit F hk in
/-- **A refinement that has the beads among its coupons** refines the graph with the beads. -/
theorem exists_refinement (F : Γ'.Refinement Γ j)
    (hk : ∀ r, ∃ c, EqOn (Γ'.coupon c) (j ∘ B.bead r) box) :
    Nonempty (Γ'.Refinement B.graph j) := by
  choose k hk using hk
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hm' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  exact ⟨{
    continuous := F.continuous
    injective := F.injective
    mapsTo_boundary := F.mapsTo_boundary
    mapsTo_support := by
      rintro _ (h | h) <;> obtain ⟨x, p, hp, rfl⟩ := mem_iUnion.1 h
      · exact .inl (mem_iUnion.2 ⟨_, p, hp, B.coupon_elim F hk x
          ⟨hp.1, hp.2.1, by rw [hp.2.2]; norm_num⟩⟩)
      · exact F.mapsTo_support (.inr (mem_iUnion.2 ⟨x.1, withHeight (B.heights x) p, ⟨hp.1,
          B.heights_mem x ⟨by rw [hp.1]; norm_num, hp.2.1, by rw [hp.2.2]; norm_num⟩, hp.2.2⟩,
            rfl⟩))
    arc := B.pieceOf F hk
    coupon := Sum.elim F.coupon k
    injective_coupon c c' h := by
      by_contra hc
      have hb : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := ⟨hm, hm, hm'⟩
      exact (B.graph.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ hb)
        (mem_image_of_mem _ hb) (F.injective ((B.coupon_elim F hk c hb).symm.trans
          ((congrArg (Γ'.coupon · _) h).trans (B.coupon_elim F hk c' hb))))
    size_eq := B.size_elim F hk
    arc_leg top c i := B.pieceOf_eq F hk ⟨hm, level_mem _, hm'⟩
      ⟨_, ⟨_, ⟨hm, level_mem _, hm'⟩, rfl⟩, (B.leg_elim F hk top c i hm hm').symm⟩
    coupon_eq := B.coupon_elim F hk
    arc_eq r q hq := by
      obtain ⟨t, ht, h⟩ := F.arc_eq r q hq
      have := (B.exists_arc_subset F hk r).choose_spec (mem_image_of_mem _ hq)
      rw [h] at this ⊢
      exact B.exists_piece_eq F (x := B.pieceOf F hk r) hq.1 ht hq.2.2 this
    size_inserted c hc := F.size_inserted c fun ⟨a, ha⟩ => hc ⟨.inl a, ha⟩
    arc_inserted c hc i i' := by
      refine B.pieceOf_eq F hk (q := (1 / 2, level false, 0)) ⟨hm, level_mem false, hm'⟩ ?_
      exact leg_inserted F (fun ⟨a, ha⟩ => hc ⟨.inl a, ha⟩) true i hm hm' ▸
        B.coupon_mem F hk hc false i' hm (level_mem _) hm'
    coupon_inserted c hc i s hs t ht z hz := by
      obtain ⟨t', ht', h⟩ := F.coupon_inserted c (fun ⟨a, ha⟩ => hc ⟨.inl a, ha⟩) i s hs t ht z hz
      have := B.coupon_mem F hk hc false i hs ht hz
      rw [h] at this ⊢
      exact B.exists_piece_eq F (x := B.pieceOf F hk (Γ'.leg false ⟨c, i⟩)) hs ht' hz this }⟩

end FurtherTheorems.GraphHQFT.UprightGraph.Bisection

end
