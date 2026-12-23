/-
The rule for quandle colourings at the darts of under strands.
-/
import Canon.Diagram.QuandleCocycle
import Canon.Lemmas.Diagram.Dart

/-!
# The rule for quandle colourings at the darts of under strands

In a colouring of an oriented link diagram by a quandle the rule at a crossing is read from one of
the two darts of the under strand, the one to the right of the over strand.  Here it is written for
every dart of an under strand, in a form that suits diagrams without orientation.

## Main statements

* `Published2.SymmetricQuandle.under_rule_iff`.
-/

open Quandles Diagram

namespace Published2.SymmetricQuandle

variable {X : Type*} [Quandle X] {D : PD}

private theorem rightUnderDart_eq (o : D.Orientation) {d : D.Dart} (hd : D.isOver d = false) :
    D.rightUnderDart o d.1 = if o.out (D.rot d) then d else D.opp d := by
  have key : ∀ (f : ZMod 4 → Bool) (b : Bool), (∀ j, f (j + 2) = !f j) → ∀ i : ZMod 4,
      (decide (i = 1 ∨ i = 3) == b) = false →
        (if b then (if f 1 then (0 : ZMod 4) else 2) else if f 0 then 3 else 1) =
          if f (i + 1) then i else i + 2 := by decide
  have h := congrArg (Prod.mk d.1) (key (fun j => o.out (d.1, j)) (D.oddOver d.1)
    (fun j => o.out_opp (d.1, j)) d.2 ((D.isOver_eq d.1 d.2).symm.trans hd))
  simp only [apply_ite (Prod.mk d.1)] at h
  exact h

private theorem rot_opp (d : D.Dart) : D.rot (D.opp d) = D.opp (D.rot d) := by
  rw [← D.rot_rot, ← D.rot_rot]

private theorem isOver_rot {d : D.Dart} (hd : D.isOver d = false) : D.isOver (D.rot d) = true :=
  (D.isOver_rot d.1 d.2).trans (congrArg not hd)

private theorem isOver_opp {d : D.Dart} (hd : D.isOver d = false) : D.isOver (D.opp d) = false := by
  rw [← D.rot_rot]
  exact (D.isOver_rot d.1 (d.2 + 1)).trans (congrArg not (isOver_rot hd))

/-- The rule of a quandle colouring at the crossings of an oriented diagram, in terms of the darts
of under strands: from a dart `d` to the opposite one the colour changes by the action of the colour
of the over strand if this strand leaves the crossing at the dart after `d`, and by the inverse
action if it arrives there. -/
theorem under_rule_iff (o : D.Orientation) {f : D.Dart → X}
    (hf : ∀ d, D.isOver d = true → f (D.opp d) = f d) :
    (∀ c, f (D.opp (D.rightUnderDart o c)) =
      f (D.rot (D.rightUnderDart o c)) ◃ f (D.rightUnderDart o c)) ↔
    ∀ d, D.isOver d = false → f (D.opp d) =
      if o.out (D.rot d) then f (D.rot d) ◃ f d else f (D.rot d) ◃⁻¹ f d := by
  constructor
  · intro h d hd
    have h1 := h d.1
    rw [rightUnderDart_eq o hd] at h1
    split_ifs at h1 ⊢ with ho
    · exact h1
    · rw [D.opp_opp, rot_opp, hf _ (isOver_rot hd)] at h1
      rw [h1, Rack.invAct_act_eq]
  · intro h c
    obtain ⟨d, rfl, hd⟩ : ∃ d : D.Dart, d.1 = c ∧ D.isOver d = false :=
      ⟨(c, if D.oddOver c then 0 else 1), rfl, by
        rw [D.isOver_eq]
        cases D.oddOver c <;> decide⟩
    rw [rightUnderDart_eq o hd]
    split_ifs with ho
    · exact (h d hd).trans (if_pos ho)
    · refine (h _ (isOver_opp hd)).trans (if_pos ?_)
      rw [rot_opp, o.out_opp, Bool.eq_false_of_not_eq_true ho]
      rfl

end Published2.SymmetricQuandle
