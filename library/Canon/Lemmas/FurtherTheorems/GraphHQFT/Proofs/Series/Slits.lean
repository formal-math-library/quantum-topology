/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Strands
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Annuli

/-!
# The slits of a graph without one coupon

A coupon with one slot is squeezed into its port and erased.  The slits of the strands of the new
graph are those of the old strands.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.map_slitSide`: the slits of the old strands.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.slitSide_first`: the slit of the strand that is not
  one of the new graph.
-/

open Set Function
open FieldTheoryResults.CutExterior FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open DefectTQFT.TetraSystem (edgeMiddle)

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}

/-- The middle of a half of the slit is on the inner circle. -/
theorem ringHeight_slit (d : Bool) :
    ringHeight (cond d 1 2) (sideMiddlePoint (cond d 2 0)) = 0 := by
  cases d <;> simp [ringHeight, ringWeight, sideMiddlePoint_apply]

theorem slitSide_eq (a : Γ.Arc) (i d : Bool) : Γ.slitSide a i d =
    Γ.cellFace ⟨(Γ.foot a i).1, i, (Γ.foot a i).2, cond d 1 2⟩ (sideMiddlePoint (cond d 2 0)) := by
  cases d
  · exact congrArg (Γ.cellFace _) (edgeMiddle_succAbove 0)
  · exact congrArg (Γ.cellFace _) (edgeMiddle_succAbove 2)

namespace IsErasable

variable {D : Fin Γ.coupons} {e : Bool} (h : Γ.IsErasable D e)

theorem notMem_changed_of_ne {x : h.erase.Cell} (hx : x.1 ≠ h.slot.1) : x ∉ range h.changed :=
  fun ⟨_, hm⟩ => hx (congrArg Sigma.fst hm.symm)

theorem old_of_ne {a : h.erase.Arc} {i : Bool} (ha : i = e ∨ a ≠ h.joined) :
    h.old a e = h.old a i := by
  rcases ha with rfl | ha
  · rfl
  · have h₁ := h.old_true_of_ne (b := a) fun ha' =>
      ha (h.keepArc.injective (Subtype.ext (ha'.trans h.old_joined_false.symm)))
    cases e <;> cases i
    exacts [rfl, h₁.symm, h₁, rfl]

/-- The foot of an old arc. -/
theorem foot_old {a : h.erase.Arc} {i : Bool} (ha : i = e ∨ a ≠ h.joined) :
    Γ.foot (h.old a e) i = ⟨Γ.keep D (h.erase.foot a i).1, (h.erase.foot a i).2⟩ := by
  rw [h.old_of_ne ha]
  cases i
  · rfl
  · exact h.perm_old_true a

theorem foot_old_joined : Γ.foot (h.old h.joined e) (!e) = Γ.first D := by
  cases e
  · exact (congrArg Γ.perm h.old_joined_false).trans (Γ.perm_above D)
  · exact h.old_joined_true

theorem foot_injective {a a' : Γ.Arc} {i : Bool} (ha : Γ.foot a i = Γ.foot a' i) : a = a' := by
  cases i
  exacts [ha, Γ.perm.injective ha]

/-- **The slits of the old strands** are squeezed to those of the graph without the coupon. -/
theorem map_slitSide (K : Γ.Squeeze D) (a : h.erase.Arc) (i d : Bool) :
    K.map 1 (Γ.slitSide (h.old a e) i d) = h.erase.slitSide a i d := by
  rw [slitSide_eq, slitSide_eq]
  by_cases hi : i = !e ∧ a = h.joined
  · obtain ⟨rfl, rfl⟩ := hi
    rw [h.foot_old_joined]
    have key := h.annuli_inner K (ringHeight_slit d)
    rw [h.annuli_old, h.annuli_new K (by simp)] at key
    exact key.symm
  · have ha : i = e ∨ a ≠ h.joined := by
      rcases Bool.eq_or_eq_not i e with rfl | rfl
      exacts [.inl rfl, .inr fun ha => hi ⟨rfl, ha⟩]
    rw [h.foot_old ha]
    refine h.map_oldCell K (x := ⟨(h.erase.foot a i).1, i, (h.erase.foot a i).2, cond d 1 2⟩)
      (.inl (h.notMem_changed.2 ?_))
    rcases Bool.eq_or_eq_not i e with rfl | rfl
    exacts [.inl rfl, .inr fun hs => hi ⟨rfl, foot_injective hs⟩]

/-- The slit of the strand between the erased coupon and the slot into which it goes. -/
theorem slitSide_first (d : Bool) :
    Γ.slitSide (Γ.legStrand e (Γ.first D)).1.1 (Γ.legStrand e (Γ.first D)).1.2 d =
      Γ.cellFace (h.oldCell (h.changed (cond d 1 2))) (sideMiddlePoint (cond d 2 0)) := by
  have h₁ : (Γ.legStrand e (Γ.first D)).1.2 = false :=
    Bool.eq_false_iff.2 fun h' => h.legStrand_first_notMem_cut ((Γ.legStrand e (Γ.first D)).2 h')
  have h₂ : (Γ.legStrand e (Γ.first D)).1.1 = Γ.sideArc D e (Γ.first D).2 := by
    rw [h.legStrand_first false, ← (Γ.strand_eq_iff.1 rfl).1]
    cases e <;> rfl
  rw [h₁, h₂, slitSide_eq]
  cases e
  · exact h.cellFace_eq_iff_changed.2 ⟨rfl, rfl, ringHeight_slit d⟩
  · rw [← h.sideArc_keep_slot]
    rfl

end IsErasable

end FurtherTheorems.GraphHQFT.CutGraph

end
