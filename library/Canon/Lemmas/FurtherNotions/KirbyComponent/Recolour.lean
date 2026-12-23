/-
Diagrams with fewer marked components.
-/
import Canon.Lemmas.FurtherNotions.KirbyComponent.Coloured

/-!
# Diagrams with fewer marked components

A diagram with fewer marked components is determined by its marked ends: when it has as many as the
given diagram, it is that diagram.  Marked ends come in pairs, so the two ends of an arc are marked
or plain together.

## Main results

* `FurtherNotions.KirbyComponent.Coloured.Le.eq_of_marks`: equal numbers of marked ends.
* `FurtherNotions.KirbyComponent.Coloured.marks_mod_two`: marked ends come in pairs.
-/

namespace FurtherNotions.KirbyComponent

namespace Ends

/-- The number of marked ends is the sum of the colours. -/
theorem sum_colours (u : Ends) : (u.colours.map Bool.toNat).sum = u.marks := by
  induction u with
  | plain a => simp [colours, marks]
  | single c => simp [colours, marks]
  | append u v hu hv => simp [colours, marks, hu, hv]

/-- Rows with the same colours have the same number of marked ends. -/
theorem marks_eq_of_colours {u v : Ends} (h : u.colours = v.colours) : u.marks = v.marks := by
  rw [← sum_colours, h, sum_colours]

variable {u v w : Ends}

/-- Rows that differ in marked ends alone have the same number of ends. -/
theorem Le.length_colours (h : u.Le v) : u.colours.length = v.colours.length := by
  induction h with
  | plain a => rfl
  | single h => rfl
  | append _ _ hu hv => simp only [colours, List.length_append, hu, hv]

/-- The colours determine a row with fewer marked ends than a given one. -/
theorem Le.eq_of_colours (hu : u.Le w) (hv : v.Le w) (h : u.colours = v.colours) : u = v := by
  induction hu generalizing v with
  | plain a =>
    cases hv
    rfl
  | single =>
    cases hv
    exact congrArg Ends.single (List.cons.inj h).1
  | append hu hu' ih ih' =>
    cases hv with
    | append hv hv' =>
      obtain ⟨h, h'⟩ := List.append_inj h (hu.length_colours.trans hv.length_colours.symm)
      rw [ih hv h, ih' hv' h']

/-- A row with fewer marked ends has no more marked ends than the given one. -/
theorem Le.marks_le (h : u.Le v) : u.marks ≤ v.marks := by
  induction h with
  | plain => exact le_rfl
  | single h => exact Bool.toNat_le_toNat h
  | append _ _ hu hv => exact Nat.add_le_add hu hv

/-- A row with fewer marked ends is the given row if it has as many of them. -/
theorem Le.eq_of_marks (h : u.Le v) (hm : v.marks ≤ u.marks) : u = v := by
  induction h with
  | plain => rfl
  | @single c c' h =>
    cases c <;> cases c' <;> first | rfl | exact absurd h (by decide) | exact absurd hm (by decide)
  | append hu hv ihu ihv =>
    have := hu.marks_le
    have := hv.marks_le
    simp only [marks] at hm
    rw [ihu (by omega), ihv (by omega)]

/-- When at most one end is marked, the number of marked ends determines a row with fewer. -/
theorem Le.eq_of_marks_eq (hu : u.Le w) (hv : v.Le w) (hw : w.marks ≤ 1) (h : u.marks = v.marks) :
    u = v := by
  induction hu generalizing v with
  | plain =>
    cases hv
    rfl
  | @single c =>
    cases hv with
    | @single c' => cases c <;> cases c' <;> first | rfl | cases h
  | append hu hu' ih ih' =>
    cases hv with
    | append hv hv' =>
      have := hu.marks_le
      have := hu'.marks_le
      have := hv.marks_le
      have := hv'.marks_le
      simp only [marks] at hw h
      rw [ih hv (by omega) (by omega), ih' hv' (by omega) (by omega)]

end Ends

namespace Coloured

variable {u v u' v' : Ends} {E : Coloured u v} {D : Coloured u' v'}

/-- A diagram with fewer marked components has fewer marked ends at the bottom. -/
theorem Le.bottom (h : E.Le D) : u.Le u' := by
  induction h with
  | strands _ _ h _ => exact h
  | comp _ _ h _ => exact h
  | tensor _ _ h h' => exact h.append h'
  | crossing h h' => exact h.append h'
  | crossingInv h h' => exact h'.append h
  | cup h => exact .plain 0
  | cap h => exact .append (.single h) (.single h)
  | ring h => exact h

/-- A diagram with fewer marked components has fewer marked ends at the top. -/
theorem Le.top (h : E.Le D) : v.Le v' := by
  induction h with
  | strands _ _ _ h => exact h
  | comp _ _ _ h => exact h
  | tensor _ _ h h' => exact h.append h'
  | crossing h h' => exact h'.append h
  | crossingInv h h' => exact h.append h'
  | cup h => exact .append (.single h) (.single h)
  | cap h => exact .plain 0
  | ring h => exact h

/-- The marked ends at the bottom are among the marked ends of the diagram. -/
theorem marks_bottom_le (D : Coloured u v) : u.marks ≤ D.marks := by
  induction D with
  | comp f g hf _ => exact hf.trans (Nat.le_add_right _ _)
  | tensor f g hf hg => exact Nat.add_le_add hf hg
  | _ => exact Nat.le_add_right _ _

/-- The marked ends at the top are among the marked ends of the diagram. -/
theorem marks_top_le (D : Coloured u v) : v.marks ≤ D.marks := by
  induction D with
  | comp f g _ hg => exact hg.trans (Nat.le_add_left _ _)
  | tensor f g hf hg => exact Nat.add_le_add hf hg
  | _ => exact Nat.le_add_left _ _

/-- Marked ends come in pairs. -/
theorem marks_mod_two (D : Coloured u v) : u.marks % 2 = v.marks % 2 := by
  induction D with
  | strands h => rw [Ends.marks_eq_of_colours h]
  | comp _ _ hf hg => exact hf.trans hg
  | ring => rfl
  | _ => simp only [Ends.marks]; omega

/-- A diagram with fewer marked components has no more marked ends than the given one. -/
theorem Le.marks_le (h : E.Le D) : E.marks ≤ D.marks := by
  induction h with
  | comp _ _ hf hg => exact Nat.add_le_add hf hg
  | tensor _ _ hf hg => exact Nat.add_le_add hf hg
  | strands h h' hu hv => exact Nat.add_le_add (Le.strands h h' hu hv).bottom.marks_le hv.marks_le
  | crossing hu hv =>
    exact Nat.add_le_add (hu.append hv).marks_le (hv.append hu).marks_le
  | crossingInv hu hv =>
    exact Nat.add_le_add (hv.append hu).marks_le (hu.append hv).marks_le
  | cup h => exact Nat.add_le_add_left (Le.cup h).top.marks_le _
  | cap h => exact Nat.add_le_add_right (Le.cap h).bottom.marks_le _
  | ring h => exact Nat.add_le_add h.marks_le h.marks_le

/-- A diagram with fewer marked components but as many marked ends is the given one. -/
theorem Le.eq_of_marks (h : E.Le D) (hm : D.marks ≤ E.marks) :
    ∃ (_ : u = u') (_ : v = v'), HEq E D := by
  induction h with
  | comp hf hg ihf ihg =>
    have := hf.marks_le
    have := hg.marks_le
    simp only [marks] at hm
    obtain ⟨rfl, rfl, hf⟩ := ihf (by omega)
    obtain ⟨-, rfl, hg⟩ := ihg (by omega)
    cases hf
    cases hg
    exact ⟨rfl, rfl, HEq.rfl⟩
  | tensor hf hg ihf ihg =>
    have := hf.marks_le
    have := hg.marks_le
    simp only [marks] at hm
    obtain ⟨rfl, rfl, hf⟩ := ihf (by omega)
    obtain ⟨rfl, rfl, hg⟩ := ihg (by omega)
    cases hf
    cases hg
    exact ⟨rfl, rfl, HEq.rfl⟩
  | cup h =>
    simp only [marks, Ends.marks] at hm
    cases (Ends.Le.single h).eq_of_marks (by simp only [Ends.marks]; omega)
    exact ⟨rfl, rfl, HEq.rfl⟩
  | cap h =>
    simp only [marks, Ends.marks] at hm
    cases (Ends.Le.single h).eq_of_marks (by simp only [Ends.marks]; omega)
    exact ⟨rfl, rfl, HEq.rfl⟩
  | ring h =>
    simp only [marks] at hm
    obtain rfl := h.eq_of_marks (by omega)
    exact ⟨rfl, rfl, HEq.rfl⟩
  | strands _ _ hu hv =>
    have := hu.marks_le
    have := hv.marks_le
    simp only [marks] at hm
    obtain rfl := hu.eq_of_marks (by omega)
    obtain rfl := hv.eq_of_marks (by omega)
    exact ⟨rfl, rfl, HEq.rfl⟩
  | crossing hu hv =>
    have := hu.marks_le
    have := hv.marks_le
    simp only [marks, Ends.marks] at hm
    obtain rfl := hu.eq_of_marks (by omega)
    obtain rfl := hv.eq_of_marks (by omega)
    exact ⟨rfl, rfl, HEq.rfl⟩
  | crossingInv hu hv =>
    have := hu.marks_le
    have := hv.marks_le
    simp only [marks, Ends.marks] at hm
    obtain rfl := hu.eq_of_marks (by omega)
    obtain rfl := hv.eq_of_marks (by omega)
    exact ⟨rfl, rfl, HEq.rfl⟩

end Coloured

end FurtherNotions.KirbyComponent
