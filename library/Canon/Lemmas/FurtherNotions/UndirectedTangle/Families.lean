/-
Framed tangles without directions by smooth families.
-/
import Canon.Lemmas.Supplements.Tangle.TransversalFamily
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Framed
import Canon.Lemmas.Tangle.FramedEndSets

/-!
# Framed tangles without directions by smooth families

Two framed tangles in one box with the same end points are the same tangle without directions
exactly if smooth families join them, all of whose members have these end points and meet the faces
of the box transversally.

## Main results

* `FurtherNotions.UndirectedTangle.mk_eq_mk_iff_exists_family`
-/

open TangleB (FramedHom)
open Supplements (MeetsFaces transversalEnds_reverse exists_transversal_framed_family)

namespace FurtherNotions.UndirectedTangle

/-- **Tangles are joined by families of ribbons.**  Two framed tangles in one box with the same end
points give the same tangle without directions exactly if, some components being reversed, a smooth
family of framed tangles leads from one to the other that keeps the end points and always meets the
faces transversally. -/
theorem mk_eq_mk_iff_exists_family {m n a c : ℕ} {T T' : FramedTangleB a c}
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (he : Set.range T.toTangleB.endPoint = Set.range T'.toTangleB.endPoint)
    (h : MeetsFaces m n T) (h' : MeetsFaces m n T') :
    (mk T h : UndirectedTangle m n) = mk T' h' ↔
      ∃ s r, ∃ F : ℝ → FramedTangleB a c, FramedTangleB.IsSmoothFamily F ∧
        TangleB.HasFixedEnds (fun t => (F t).toTangleB) ∧ (T.reverse s r).IsReparam (F 0) ∧
          (F 1).IsReparam T' ∧ ∀ t, MeetsFaces m n (F t) := by
  have hT := FramedHom.isClassOf_mk T ⟨rfl, rfl⟩
  have hT' := FramedHom.isClassOf_mk T' ⟨rfl, rfl⟩
  constructor
  · intro e
    rw [← ofClass_eq_mk hT h.1 h.2.1 h, ← ofClass_eq_mk hT' h'.1 h'.2.1 h', ofClass_eq_iff] at e
    obtain ⟨s, r, hr⟩ := e.exists_isClassOf_reverse hT
    have hi := (hr.freeEndIsotopic hT').fixedEndIsotopic_of_endPoints_eq hw hh
      ((TangleB.range_endPoint_congr (T := T.toTangleB.reverse s r) (T' := T.toTangleB) rfl
        (TangleB.carrier_reverse _ s r)).trans he)
    obtain ⟨F, hF, hE, h₀, h₁, ht⟩ :=
      exists_transversal_framed_family hi (transversalEnds_reverse h.2.2 s r) h'.2.2
    have hb := fun t => TangleB.HasFixedEnds.botWord_topWord_eq hF.1 hE t
    have e₁ := h₁.toTangleB
    exact ⟨s, r, F, hF, hE, h₀, h₁, fun t =>
      ⟨by rw [(hb t).1, ← (hb 1).1, e₁.botWord_eq, h'.1],
        by rw [(hb t).2, ← (hb 1).2, e₁.topWord_eq, h'.2.1], ht t⟩⟩
  · rintro ⟨s, r, F, hF, hE, h₀, h₁, -⟩
    have hi : (T.reverse s r).FreeEndIsotopic T' :=
      (FramedTangleB.FixedEndIsotopic.isotopic ⟨F, hF, hE, h₀, h₁⟩).freeEndIsotopic
    exact (Quot.sound ⟨a, c, T, T.reverse s r, rfl, rfl,
      .inr ⟨rfl, rfl, (T.framing_reverse s r).symm⟩⟩ :
        mk T h = mk (T.reverse s r) ⟨hi.botWord_eq ▸ h'.1, hi.topWord_eq ▸ h'.2.1,
          transversalEnds_reverse h.2.2 s r⟩).trans (Quot.sound ⟨a, c, _, _, rfl, rfl, .inl hi⟩)

end FurtherNotions.UndirectedTangle
