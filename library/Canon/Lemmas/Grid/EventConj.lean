/-
The first crossing of a braid word may be moved to its end by grid moves.
-/
import Canon.Lemmas.Grid.EventWordEq
import Canon.Lemmas.Grid.EventLabel

/-!
# Rotation of the braid word

Rotating a valid list of events rotates its list of jumps, hence its braid word.  So two lists
whose braid words differ by moving the first crossing to the end are joined by grid moves.
-/

namespace Grid

namespace Events

/-- The jump that makes a single crossing makes this crossing only. -/
private theorem wordOf_unitJump_singleton (l : ℕ × Bool) : wordOf [unitJump l] = [l] := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [wordOf, unitJump, letters]

/-- Coloured lists of events whose braid words differ by moving the first crossing to the end
are joined by labelled grid moves, if the colours of the strands of the second are those of the
first after that crossing. -/
theorem joined_rotate {l : ℕ} {χ : ℝ → Fin l} (hc : DenseColours χ) {s : ℕ} {l₀ : ℕ × Bool}
    {w : List (ℕ × Bool)} (hl : l₀.1 + 1 < s) (hw : ∀ l' ∈ w, l'.1 + 1 < s)
    (L : List (Fin l)) :
    Joined χ (s, l₀ :: w) L (s, w ++ [l₀]) (labelStep L (unitJump l₀)) := by
  refine Joined.of_forall fun hL hinv => ?_
  have hlw : ∀ l' ∈ l₀ :: w, l'.1 + 1 < s := by
    intro l' hl'
    rcases List.mem_cons.1 hl' with rfl | h
    · exact hl
    · exact hw l' h
  obtain ⟨E, hE, hs, hcol, hlE, hJ⟩ := exists_valid_jw hc s (l₀ :: w) hlw L hL hinv
  cases E with
  | nil => simp [jw] at hJ
  | cons e E₁ =>
    have hJ' : sym (init (e :: E₁)) e :: jw (step (init (e :: E₁)) e) E₁ =
        unitJump l₀ :: (w.map unitJump ++ closing s) := by
      simpa [jw] using hJ
    obtain ⟨h1, h2⟩ := List.cons_eq_cons.1 hJ'
    have hv : Valid ([e] ++ E₁) := hE
    have hE' : Valid (E₁ ++ [e]) := hv.rotate
    have hcolv : Coloured χ ([e] ++ E₁) := hcol
    have hcol' : Coloured χ (E₁ ++ [e]) := hcolv.perm List.perm_append_comm
    have hm : MoveEquiv χ (e :: E₁) (E₁ ++ [e]) := moveEquiv_rotate hv
    have hs' : strands (E₁ ++ [e]) = s := by
      rw [hv.strands_rotate]
      exact hs
    have hb : jw (init ([e] ++ E₁)) [e] = [sym (init (e :: E₁)) e] := rfl
    have hjw : jw (init (E₁ ++ [e])) (E₁ ++ [e]) =
        (w.map unitJump ++ closing s) ++ [unitJump l₀] := by
      have h := hv.jw_rotate
      have ha : after (init ([e] ++ E₁)) [e] = step (init (e :: E₁)) e := rfl
      rw [ha, hb, h2, h1] at h
      exact h
    have hl' : labels χ (init (E₁ ++ [e])) = labelStep L (unitJump l₀) := by
      rw [hv.labels_init_rotate hcolv, hb, h1]
      show labelStep (labels χ (init (e :: E₁))) (unitJump l₀) = _
      rw [hlE]
    refine joined_of_exists hc hE hE' hcol hcol' hs ?_ hlE hs' ?_ hl' hm
    · show wordOf (jw (init (e :: E₁)) (e :: E₁)) = l₀ :: w
      rw [hJ]
      exact wordOf_map_unitJump_append_closing s (l₀ :: w)
    · show wordOf (jw (init (E₁ ++ [e])) (E₁ ++ [e])) = w ++ [l₀]
      rw [hjw, wordOf_append, wordOf_map_unitJump_append_closing, wordOf_unitJump_singleton]

end Events

end Grid
