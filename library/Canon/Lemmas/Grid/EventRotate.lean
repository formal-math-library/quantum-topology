/-
Rotating a valid list of events so that a given place of its list of jumps comes first.
-/
import Canon.Lemmas.Grid.EventDiagram
import Canon.Lemmas.Grid.EventLabel
import Canon.Lemmas.Grid.EventState

/-!
# Rotation of a valid list of events

A valid coloured list of real events whose list of jumps is `J₁ ++ J₂` is joined by labelled grid
moves to a valid coloured list with the same number of strands whose list of jumps is
`J₂ ++ J₁`: the list rotated by the length of `J₁`.  The colours of its strands are those of the
given list after the jumps of `J₁`.  With this, a change of a list of events at any place reduces
to a change at its beginning.
-/

namespace Grid

namespace Events

variable {l : ℕ} {χ : ℝ → Fin l}

/-- A valid coloured list of real events may be rotated so that any given place of its list of
jumps comes first; the colours of the strands change by the jumps that are moved to the end. -/
theorem Valid.exists_rotate_jw {E : List (ℝ × ℝ)} (hv : Valid E) (hcol : Coloured χ E)
    {J₁ J₂ : List (ℕ × ℕ × Bool)} (hJ : jw (init E) E = J₁ ++ J₂) :
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labelsAfter (labels χ (init E)) J₁ ∧
      jw (init E') E' = J₂ ++ J₁ := by
  have hlen : J₁.length ≤ E.length := by
    have h := congrArg List.length hJ
    rw [length_jw, List.length_append] at h
    omega
  have hE : E.take J₁.length ++ E.drop J₁.length = E := List.take_append_drop _ _
  have hv' : Valid (E.take J₁.length ++ E.drop J₁.length) := by rw [hE]; exact hv
  have hsplit : jw (init E) (E.take J₁.length) ++
      jw (after (init E) (E.take J₁.length)) (E.drop J₁.length) = J₁ ++ J₂ := by
    rw [← jw_append, hE, hJ]
  have hl : (jw (init E) (E.take J₁.length)).length = J₁.length := by
    rw [length_jw, List.length_take, Nat.min_eq_left hlen]
  obtain ⟨h₁, h₂⟩ := List.append_inj hsplit hl
  have hcol' : Coloured χ (E.take J₁.length ++ E.drop J₁.length) := by rw [hE]; exact hcol
  refine ⟨E.drop J₁.length ++ E.take J₁.length, hv'.rotate, ?_, ?_,
    hcol'.perm List.perm_append_comm, ?_, ?_⟩
  · have := moveEquiv_rotate (χ := χ) hv'
    rwa [hE] at this
  · rw [hv'.strands_rotate, hE]
  · rw [hv'.labels_init_rotate hcol', hE, h₁]
  · rw [hv'.jw_rotate, hE, h₁, h₂]

end Events

end Grid
