/-
A crossing followed by its inverse may be inserted in a braid word by grid moves.
-/
import Canon.Lemmas.Grid.EventWordEq

/-!
# Insertion of a crossing and its inverse

At any place of a valid list of real events a strand may be made to jump over a neighbouring
strand and back: a jump without crossing is inserted and then split at a height beyond the
neighbour.  Hence two lists whose braid words differ by a crossing followed by its inverse are
joined by grid moves.
-/

namespace Grid

namespace Events

/-- The crossings of a list of jumps that begins with a given jump. -/
private theorem wordOf_cons_jump (j : ℕ × ℕ × Bool) (J : List (ℕ × ℕ × Bool)) :
    wordOf (j :: J) = letters j.1 j.2.1 ++ wordOf J := by
  simp [wordOf]

/-- The jumps of `closing s` make no crossing. -/
private theorem wordOf_closing_eq_nil (s : ℕ) : wordOf (closing s) = [] := by
  simpa using wordOf_map_unitJump_append_closing s []

/-- The crossings of the jumps that make the single crossings of a word are the word. -/
private theorem wordOf_map_unitJump_eq (s : ℕ) (w : List (ℕ × Bool)) :
    wordOf (w.map unitJump) = w := by
  have h := wordOf_map_unitJump_append_closing s w
  rwa [wordOf_append, wordOf_closing_eq_nil, List.append_nil] at h

/-- Coloured lists of events whose braid words differ by the insertion of a crossing followed by
its inverse, the words being words on `s` strands, and whose strands have the same colours, are
joined by labelled grid moves. -/
theorem joined_free {l : ℕ} {χ : ℝ → Fin l} (hc : DenseColours χ) {s : ℕ}
    {u v : List (ℕ × Bool)} {i : ℕ} (b : Bool) (hi : i + 1 < s)
    (hu : ∀ l ∈ u, l.1 + 1 < s) (hv : ∀ l ∈ v, l.1 + 1 < s) (L : List (Fin l)) :
    Joined χ (s, u ++ v) L (s, u ++ (i, b) :: (i, !b) :: v) L := by
  refine Joined.of_forall fun hL hinv => ?_
  have huv : ∀ l ∈ u ++ v, l.1 + 1 < s := by
    intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact hu l h
    · exact hv l h
  obtain ⟨E, hE, hs, hcol, hlE, hJ⟩ := exists_valid_jw hc s (u ++ v) huv L hL hinv
  have hJ' : jw (init E) E = u.map unitJump ++ (v.map unitJump ++ closing s) := by
    rw [hJ, List.map_append, List.append_assoc]
  have hwE : word E = u ++ v := by
    show wordOf (jw (init E) E) = u ++ v
    rw [hJ]
    exact wordOf_map_unitJump_append_closing s (u ++ v)
  -- the rank `p` of the strand that jumps, and the rank `r` that it visits
  obtain ⟨p, r, hp, hr, hpr⟩ : ∃ p r : ℕ, p < s ∧ r < s ∧
      letters p r ++ letters r p = [(i, b), (i, !b)] := by
    cases b
    · exact ⟨i, i + 1, by omega, hi, by rw [letters_succ_right, letters_succ_left]; rfl⟩
    · exact ⟨i + 1, i, hi, by omega, by rw [letters_succ_right, letters_succ_left]; rfl⟩
  obtain ⟨E₁, hE₁, hm₁, hs₁, hcol₁, hl₁, hJ₁⟩ :=
    exists_insert_hop hc hE hcol hJ' (p := p) (hs ▸ hp) true
  obtain ⟨E₂, hE₂, hm₂, hs₂, hcol₂, hl₂, u₁, u₂, hJ₂⟩ :=
    exists_split hc hE₁ hcol₁ hJ₁ (r := r) (by
      rw [hs₁, hs]
      exact hr)
  refine joined_of_exists hc hE hE₂ hcol hcol₂ hs hwE hlE (by rw [hs₂, hs₁, hs]) ?_
    (by rw [hl₂, hl₁, hlE]) (hm₁.trans hE₁ hm₂)
  show wordOf (jw (init E₂) E₂) = u ++ (i, b) :: (i, !b) :: v
  rw [hJ₂, wordOf_append, wordOf_cons_jump, wordOf_cons_jump, wordOf_map_unitJump_eq s,
    wordOf_map_unitJump_append_closing, ← List.append_assoc (letters p r), hpr]
  rfl

end Events

end Grid
