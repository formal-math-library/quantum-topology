/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Halves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Weight

/-!
# Arcs, ends and coupons of a graph with an inserted coupon

The new graph has one more arc, one more coupon, and the two ends on it.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.endOld`, `arcOld`: the old ends and arcs.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.bijective_arc`, `bijective_end`: all arcs and ends.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.besideCoupon_leg`: the objects beside old coupons.
-/

open CategoryTheory Function

universe v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

/-- An end of an old arc in the new graph. -/
abbrev RibbonGraph.Insertion.endOld {ι : Type} (h : Γ.Leg ⊕ ι) : Γ'.Leg ⊕ ι :=
  Sum.map J.leg id h

namespace RibbonGraph.Insertion

/-- An old arc in the new graph.  For the divided arc this is the piece with its end `false`. -/
def arcOld (r : Fin Γ.arcs) : Fin Γ'.arcs :=
  (J.half (r, false)).1

/-- The halves of arcs other than that beyond the new coupon. -/
theorem half_eq {a : Fin Γ.arcs × Bool} (ha : a ≠ (J.whole, true)) :
    J.half a = (J.arcOld a.1, a.2) := by
  obtain ⟨r, e⟩ := a
  by_cases hr : r = J.whole
  · subst hr
    cases e
    exacts [rfl, absurd rfl ha]
  · rw [J.half_of_ne hr, arcOld, J.half_of_ne hr]

/-- All arcs of the new graph. -/
theorem bijective_arc :
    Bijective fun r : Option (Fin Γ.arcs) => r.elim (J.piece false) J.arcOld := by
  have h₁ : ∀ r, J.arcOld r ≠ J.piece false := fun r h =>
    J.half_ne_piece (r, false) false (Prod.ext h rfl)
  refine ⟨?_, fun r' => ?_⟩
  · rintro (_ | r) (_ | r') h
    · rfl
    · exact absurd h.symm (h₁ r')
    · exact absurd h (h₁ r)
    · exact congrArg some (congrArg Prod.fst (J.half_injective (Prod.ext h rfl)))
  · rcases J.half_cases (r', false) with ⟨⟨r, e⟩, h⟩ | ⟨e, h⟩
    · obtain rfl : e = false := congrArg Prod.snd h
      exact ⟨some r, congrArg Prod.fst h⟩
    · obtain rfl : false = e := congrArg Prod.snd h
      exact ⟨none, (congrArg Prod.fst h).symm⟩

/-- All ends of arcs of the new graph. -/
theorem bijective_end (ι : Type) :
    Bijective (Sum.elim (J.endOld (ι := ι)) fun e => .inl (J.inner e)) := by
  refine ⟨?_, ?_⟩
  · rintro (h | e) (h' | e') hh
    · exact congrArg Sum.inl (J.leg_injective.sumMap injective_id hh)
    · rcases h with l | a
      · exact absurd (Sum.inl_injective hh) (J.leg_ne_inner l e')
      · cases hh
    · rcases h' with l | a
      · exact absurd (Sum.inl_injective hh).symm (J.leg_ne_inner l e)
      · cases hh
    · have h := congrArg (fun l => (Leg.tip l).2) (Sum.inl_injective hh)
      simp only [tip_inner] at h
      rw [h]
  · rintro (l | a)
    · rcases J.leg_cases l with ⟨l, rfl⟩ | ⟨e, rfl⟩
      exacts [⟨.inl (.inl l), rfl⟩, ⟨.inr e, rfl⟩]
    · exact ⟨.inl (.inr a), rfl⟩

/-- The number of places on a base of an old coupon. -/
theorem length_leg (c : Fin Γ.coupons) (top : Bool) :
    (Γ'.legs (J.coupon (some c)) top).length = (Γ.legs c top).length := by
  rw [J.legs_eq, List.length_map]

/-- The objects at the bases of an old coupon. -/
theorem besideCoupon_leg {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {ob : Γ.Leg → Bool → Bool → Fin 3 → C} {ob' : Γ'.Leg → Bool → Bool → Fin 3 → C}
    (h : ∀ l o, ob' (J.leg l) true o 1 = ob l true o 1) (c : Fin Γ.coupons) (top : Bool)
    (l : Fin ((Γ'.legs (J.coupon (some c)) top).length + 1)) :
    besideCoupon ob' (J.coupon (some c)) top l =
      besideCoupon ob c top (l.cast (congrArg Nat.succ (J.length_leg c top))) := by
  have h' : ∀ top (i : Fin (Γ'.legs (J.coupon (some c)) top).length) o,
      ob' ⟨J.coupon (some c), top, i⟩ true o 1 =
        ob ⟨c, top, i.cast (J.length_leg c top)⟩ true o 1 :=
    fun top i o => h ⟨c, top, i.cast (J.length_leg c top)⟩ o
  refine l.cases ?_ fun i => h' top i top
  exact dite_congr (congrArg (0 < ·) (J.length_leg c false)) (fun _ => h' _ _ _) fun _ =>
    dite_congr (congrArg (0 < ·) (J.length_leg c true)) (fun _ => h' _ _ _) fun _ => rfl

/-- All places on the new coupon. -/
theorem inner_eq (top : Bool) (i : Fin (Γ'.legs (J.coupon none) top).length) :
    (⟨J.coupon none, top, i⟩ : Γ'.Leg) = J.inner (J.below.2 != top) := by
  rcases J.leg_cases ⟨J.coupon none, top, i⟩ with ⟨l, h⟩ | ⟨e, h⟩
  · exact absurd (J.coupon.injective (congrArg Sigma.fst h)) (by simp)
  · have h₁ : (J.below.2 != e) = top := congrArg (fun l : Γ'.Leg => l.2.1) h
    have h₂ : e = (J.below.2 != (J.below.2 != e)) := by
      cases J.below.2 <;> cases e <;> rfl
    rw [← h, ← h₁, ← h₂]

section Beside

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ob : Γ'.Leg → Bool → Bool → Fin 3 → C}
  {top : Bool} (i : Fin (Γ'.legs (J.coupon none) top).length)

/-- The object on the left of the new coupon. -/
theorem besideCoupon_castSucc : besideCoupon ob (J.coupon none) top i.castSucc =
    ob (J.inner (J.below.2 != false)) true true 1 := by
  have h : i.castSucc = 0 := Fin.ext (Nat.lt_one_iff.1 (i.2.trans_eq (J.length_inner top)))
  rw [h]
  exact (dif_pos ((J.length_inner false).symm ▸ one_pos)).trans
    (congrArg (fun l => ob l true true 1) (J.inner_eq false _))

/-- The object on the right of the new coupon. -/
theorem besideCoupon_succ : besideCoupon ob (J.coupon none) top i.succ =
    ob (J.inner (J.below.2 != top)) true top 1 :=
  congrArg (fun l => ob l true top 1) (J.inner_eq top i)

end Beside

end RibbonGraph.Insertion

end FurtherTheory.GraphHQFT

end
