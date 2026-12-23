/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Pieces
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Incidence

/-!
# The halves of arcs of a graph with an inserted coupon

A coupon divides an arc in two pieces.  So there are two more halves of arcs, those that end in the
new coupon.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.piece`: the two pieces.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.half`: the half of an arc of the new graph with the
  end of a half of an old one.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.leg`, `inner`: the places on the old coupons and on
  the new one.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.half_cases`, `leg_cases`: these are all halves and
  places.
-/

open Function

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.Insertion

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

/-- The piece of the divided arc with the end `e` on the new coupon. -/
def piece (e : Bool) : Fin Γ'.arcs :=
  bif J.below.2 == e then J.below.1 else J.above

/-- The divided arc. -/
def whole : Fin Γ.arcs :=
  J.arc J.below.1

open scoped Classical in
/-- The half of an arc of the new graph with the end of a half of an old one. -/
def half (a : Fin Γ.arcs × Bool) : Fin Γ'.arcs × Bool :=
  (if a.1 = J.whole then J.piece !a.2 else surjInv J.arc_surjective a.1, a.2)

/-- A place on an old coupon in the new graph. -/
def leg (l : Γ.Leg) : Γ'.Leg :=
  ⟨J.coupon (some l.1), l.2.1, l.2.2.cast (by rw [J.legs_eq, List.length_map])⟩

theorem length_inner (top : Bool) : (Γ'.legs (J.coupon none) top).length = 1 := by
  cases top
  · rw [J.legs_false]; rfl
  · rw [J.legs_true]; rfl

/-- The place of the end `e` of a piece on the new coupon. -/
def inner (e : Bool) : Γ'.Leg :=
  ⟨J.coupon none, J.below.2 != e, ⟨0, (J.length_inner _).symm ▸ one_pos⟩⟩

theorem arc_piece (e : Bool) : J.arc (J.piece e) = J.whole := by
  unfold piece
  cases J.below.2 == e
  exacts [J.arc_above, rfl]

theorem piece_injective : Injective J.piece := by
  have h := J.below_ne_above
  intro e e'
  unfold piece
  cases hb : J.below.2 <;> cases e <;> cases e' <;> simp [h, h.symm]

theorem eq_piece {r : Fin Γ'.arcs} (h : J.arc r = J.whole) : ∃ e, r = J.piece e := by
  rcases J.arc_eq_arc_iff.1 h with rfl | ⟨-, h⟩ | ⟨rfl, -⟩
  · exact ⟨J.below.2, by simp [piece]⟩
  · exact absurd h J.below_ne_above
  · exact ⟨!J.below.2, by simp [piece]⟩

theorem half_whole (e : Bool) : J.half (J.whole, e) = (J.piece !e, e) := by
  rw [half, if_pos rfl]

theorem half_of_ne {a : Fin Γ.arcs × Bool} (h : a.1 ≠ J.whole) :
    J.half a = (surjInv J.arc_surjective a.1, a.2) := by
  rw [half, if_neg h]

theorem half_snd (a : Fin Γ.arcs × Bool) : (J.half a).2 = a.2 :=
  rfl

theorem arc_half (a : Fin Γ.arcs × Bool) : J.arc (J.half a).1 = a.1 := by
  by_cases h : a.1 = J.whole
  · rw [half, if_pos h, arc_piece, h]
  · rw [half_of_ne J h]
    exact surjInv_eq _ _

theorem half_injective : Injective J.half := fun a b h =>
  Prod.ext ((J.arc_half a).symm.trans ((congrArg (fun c => J.arc c.1) h).trans (J.arc_half b)))
    ((J.half_snd a).symm.trans ((congrArg Prod.snd h).trans (J.half_snd b)))

theorem half_ne_piece (a : Fin Γ.arcs × Bool) (e : Bool) : J.half a ≠ (J.piece e, e) := fun h => by
  have h₁ : a.1 = J.whole := (J.arc_half a).symm.trans ((congrArg (fun c => J.arc c.1) h).trans
    (J.arc_piece e))
  obtain ⟨r, e'⟩ := a
  obtain rfl : r = J.whole := h₁
  rw [half_whole] at h
  have h₂ := J.piece_injective (congrArg Prod.fst h)
  have h₃ : e' = e := congrArg Prod.snd h
  simp [h₃] at h₂

/-- **All halves of arcs** of the new graph. -/
theorem half_cases (b : Fin Γ'.arcs × Bool) : (∃ a, J.half a = b) ∨ ∃ e, b = (J.piece e, e) := by
  obtain ⟨r, e⟩ := b
  by_cases h : J.arc r = J.whole
  · obtain ⟨e', rfl⟩ := J.eq_piece h
    by_cases he : e' = e
    · exact .inr ⟨e, by rw [he]⟩
    · refine .inl ⟨(J.whole, e), ?_⟩
      rw [half_whole, Bool.eq_not_of_ne he]
  · refine .inl ⟨(J.arc r, e), ?_⟩
    rw [half_of_ne J h]
    refine Prod.ext ?_ rfl
    rcases J.arc_eq_arc_iff.1 (surjInv_eq J.arc_surjective (J.arc r)) with h' | ⟨-, h'⟩ | ⟨-, h'⟩
    · exact h'
    · exact absurd (h' ▸ J.arc_above) h
    · exact absurd (h' ▸ rfl) h

theorem tip_inner (e : Bool) : (J.inner e).tip = (J.piece e, e) := by
  have key : ∀ (top : Bool) (i : Fin (Γ'.legs (J.coupon none) top).length),
      (Γ'.legs (J.coupon none) top).get i = bif top then (J.above, !J.below.2) else J.below := by
    intro top i
    have hi := List.get_mem _ i
    cases top
    · exact List.mem_singleton.1
        ((congrArg ((Γ'.legs (J.coupon none) false).get i ∈ ·) J.legs_false).mp hi)
    · exact List.mem_singleton.1
        ((congrArg ((Γ'.legs (J.coupon none) true).get i ∈ ·) J.legs_true).mp hi)
  refine (key _ _).trans ?_
  show (bif J.below.2 != e then (J.above, !J.below.2) else J.below) = _
  unfold piece
  obtain h | h : e = J.below.2 ∨ e = !J.below.2 := by cases e <;> cases J.below.2 <;> simp
  · simp [h]
  · cases hb : J.below.2 <;> simp [h, hb]

/-- The end of an arc at a place on an old coupon. -/
theorem tip_leg (l : Γ.Leg) : (J.leg l).tip = J.half l.tip := by
  have h : l.tip = Prod.map J.arc id (J.leg l).tip := by
    have : ∀ (L L' : List (Fin Γ.arcs × Bool)) (hL : L = L') (i : Fin L.length),
        L.get i = L'.get (i.cast (by rw [hL])) := by rintro L _ rfl i; rfl
    refine (this _ _ (J.legs_eq l.1 l.2.1) l.2.2).trans ?_
    rw [List.get_eq_getElem, List.getElem_map]
    rfl
  rcases J.half_cases (J.leg l).tip with ⟨a, ha⟩ | ⟨e, he⟩
  · rw [← ha, h, ← ha]
    refine congrArg J.half (Prod.ext ?_ rfl)
    exact (J.arc_half a).symm
  · have h' := Leg.injective_tip (he.trans (J.tip_inner e).symm)
    have := J.coupon.injective (congrArg Sigma.fst h')
    simp at this

/-- **All places** on coupons of the new graph. -/
theorem leg_cases (l : Γ'.Leg) : (∃ l₀, J.leg l₀ = l) ∨ ∃ e, J.inner e = l := by
  obtain ⟨c, top, i⟩ := l
  obtain ⟨_ | c, rfl⟩ := J.coupon.surjective c
  · refine .inr ⟨J.below.2 != top, ?_⟩
    have h : (J.below.2 != (J.below.2 != top)) = top := by cases J.below.2 <;> cases top <;> rfl
    have key : ∀ top' (_ : top' = top) (i' : Fin (Γ'.legs (J.coupon none) top').length),
        (⟨J.coupon none, top', i'⟩ : Γ'.Leg) = ⟨J.coupon none, top, i⟩ := by
      rintro top' rfl i'
      have h := J.length_inner top'
      have : i' = i := Fin.ext (by omega)
      rw [this]
    exact key _ h _
  · exact .inl ⟨⟨c, top, i.cast (by rw [J.legs_eq, List.length_map])⟩, rfl⟩

theorem leg_injective : Injective J.leg := fun l l' h => Leg.injective_tip
  (J.half_injective (((J.tip_leg l).symm.trans (congrArg Leg.tip h)).trans (J.tip_leg l')))

theorem leg_ne_inner (l : Γ.Leg) (e : Bool) : J.leg l ≠ J.inner e := fun h =>
  J.half_ne_piece l.tip e ((J.tip_leg l).symm.trans ((congrArg Leg.tip h).trans (J.tip_inner e)))

end FurtherTheory.GraphHQFT.RibbonGraph.Insertion

end
