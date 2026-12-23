/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.OfUpright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bisected
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.LabelledColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Moved

/-!
# Upright graphs between surfaces after coupons are erased

An upright graph with beads refines another graph, in which the beads remain.  Then this graph ends
at the marked points as well.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism.erased`: the graph between marked surfaces.
* `FurtherTheorems.GraphHQFT.UprightBordism.erased`: the coloured graph between coloured surfaces.
* `FurtherTheorems.GraphHQFT.UprightBordism.erasedRefinement`: the graph with beads refines it.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT.RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

namespace UprightGraph.Bisection

variable {W : HQFT.Cobordism.{0} 2} {Γ T : UprightGraph W} {b : Γ.Bisection}
  {E : b.graph.Refinement T id} (hE : ∀ r, .inr r ∈ range E.coupon)

include hE

/-- An arc of which a piece runs on an arc is attached where the piece is. -/
theorem arc_mem_range (y : Γ.Piece) : E.arc y ∈ range (T.leg y.2) := by
  obtain ⟨d, hd⟩ := hE y.1
  exact ⟨_, (E.arc_leg_of_eq hd y.2 (0 : Fin 1)).symm⟩

/-- The free ends of the pieces are free ends of the arcs on which they run. -/
theorem arc_eq_of_free {y : Γ.Piece} {e : Bool} (hy : y ∉ range (b.graph.leg !e)) {q : ℝ × ℝ}
    (hq : q ∈ unitTile) : E.arc y ∉ range (T.leg !e) ∧
      b.piece y (q.1, level e, q.2) = T.arc (E.arc y) (q.1, level e, q.2) := by
  obtain ⟨rfl, -, -⟩ := b.piece_free hy
  obtain ⟨t, ht, h⟩ := E.arc_eq y (q.1, level y.2, q.2) ⟨hq.1, level_mem _, hq.2⟩
  have hb := (b.graph.arc_level_mem_boundary_iff y y.2 hq).2 hy
  rw [h] at hb
  obtain ⟨e', hf, rfl : t = level e'⟩ := (T.arc_mem_boundary_iff _ ⟨hq.1, ht, hq.2⟩).1 hb
  obtain rfl | rfl : e' = y.2 ∨ e' = !y.2 := by cases e' <;> cases y.2 <;> simp
  · exact ⟨hf, h⟩
  · exact (hf (by rw [Bool.not_not]; exact arc_mem_range hE y)).elim

end UprightGraph.Bisection

namespace UprightCobordism

/-- The arc at a marked point is not attached there. -/
theorem arcAt_notMem_range (P : UprightCobordism M N) (i : Marks M N) :
    P.arcAt i ∉ range (P.graph.leg !markEnd i) :=
  (P.graph.arc_level_mem_boundary_iff _ _ mid_mem_unitTile).1
    (P.tile_eq i _ mid_mem_unitTile ▸ P.range_place ▸ mem_range_self _)

/-- The marked points are on the graph. -/
theorem place_mem_support (P : UprightCobordism M N) (i : Marks M N) :
    P.place (markTile i (1 / 2, 0)) ∈ P.graph.support :=
  .inr (mem_iUnion.2 ⟨P.arcAt i, (1 / 2, level (markEnd i), 0), ⟨rfl, level_mem _, rfl⟩,
    (P.tile_eq i _ mid_mem_unitTile).symm⟩)

variable (P : UprightCobordism M N) {b : P.graph.Bisection} {T : UprightGraph P.space}
  (E : b.graph.Refinement T id) (hE : ∀ r, .inr r ∈ range E.coupon) {g : C(↥T.supportᶜ, X)}
  (hg : UprightGraph.Refinement.Agree id (b.map P.map) g)

include hg in
theorem map_place_eq {m : M.M ⊕ N.M} (h : ∀ i : Marks M N, markTile i (1 / 2, 0) ≠ m)
    (h' : P.place m ∈ T.supportᶜ) : g ⟨P.place m, h'⟩ = P.map ⟨P.place m, P.place_notMem h⟩ :=
  (hg ⟨_, (P.bisected b).place_notMem h⟩ ⟨_, h'⟩ rfl).symm

/-- **The graph after coupons are erased**, between the same marked surfaces. -/
def erased : UprightCobordism M N where
  space := P.space
  graph := T
  map := g
  place := P.place
  injective_place := P.injective_place
  range_place := P.range_place
  arcAt i := E.arc ((P.bisected b).arcAt i)
  tile_eq i q hq := ((P.bisected b).tile_eq i q hq).trans
    (b.arc_eq_of_free hE ((P.bisected b).arcAt_notMem_range i) hq).2
  exists_arcAt r e hr := by
    have hb := (T.arc_level_mem_boundary_iff r e mid_mem_unitTile).2 hr
    rcases E.mapsTo_support (.inr (mem_iUnion.2
      ⟨r, (1 / 2, level e, 0), ⟨rfl, level_mem e, rfl⟩, rfl⟩)) with h | h <;>
      simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩ := h
      exact (b.graph.coupon_notMem_boundary c ⟨hs, ht, by norm_num⟩ (h ▸ hb)).elim
    · obtain ⟨y, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := h
      obtain ⟨e', he, rfl : t = level e'⟩ := (b.graph.arc_mem_boundary_iff y
        ⟨by norm_num, ht, by norm_num⟩).1 (h ▸ hb)
      obtain ⟨i, rfl, rfl⟩ := (P.bisected b).exists_arcAt y e' he
      exact ⟨i, T.eq_of_arc_eq mid_mem_unitTile
        ((b.arc_eq_of_free hE he mid_mem_unitTile).2.symm.trans h)⟩
  map_inl m h := (P.map_place_eq hg (fun i => by
    rcases i with i | i
    exacts [fun e => m.2 i (Sum.inl_injective e), Sum.inr_ne_inl]) h).trans (P.map_inl m _)
  map_inr m h := (P.map_place_eq hg (fun i => by
    rcases i with i | i
    exacts [Sum.inl_ne_inr, fun e => m.2 i (Sum.inr_injective e)]) h).trans (P.map_inr m _)

end UprightCobordism

namespace UprightBordism

variable [PathConnectedSpace X] (P : UprightBordism M N) {b : P.graph.Bisection}
  {T : UprightGraph P.space} (E : b.graph.Refinement T id) (hE : ∀ r, .inr r ∈ range E.coupon)
  {g : C(↥T.supportᶜ, X)} (hg : UprightGraph.Refinement.Agree id (b.map P.map) g)
  {u : T.Colouring φ g S} (κ : E.ColouringIso hg (P.bisected b).colouring u)

/-- **The coloured graph after coupons are erased**, between the same coloured surfaces. -/
def erased : UprightBordism M N where
  toUprightCobordism := P.toUprightCobordism.erased E hE hg
  colouring := u
  colourIso i := S.action.compIso
    (UprightCobordism.between_mul_arcElem (P := P.toUprightCobordism.erased E hE hg)
      (P' := P.toUprightCobordism.bisected b) E (fun _ => rfl) hg i _ _)
    ((P.bisected b).colourIso i) (E.arcIso hg κ.iso rfl)

/-- The graph with beads refines it. -/
def erasedRefinement : (P.bisected b).Refinement (P.erased E hE hg κ) where
  toDiffeomorph := .refl _ _ _
  isPreserving := P.space.orientation.isPreserving_id
  place_eq _ := rfl
  refines := E
  agree := hg
  colouringIso := κ
  compIso_colourIso _ := rfl

end UprightBordism

end FurtherTheorems.GraphHQFT

end
