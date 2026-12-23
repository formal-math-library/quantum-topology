/-
The order of the feet of a word of chords between the edges of a link.
-/
import Canon.Lemmas.Kontsevich.Link.Picture

/-!
# The order of the feet of a word of chords on a link

The feet of a word of chords on the edges of a link are placed on the circles of the components
by `Kontsevich.LinkInvariance.footCoord`.  Here we describe their order without real numbers.

* `Kontsevich.LinkInvariance.footCoord_le_footCoord_iff`: a foot comes before another when its
  edge has the smaller rank, or when they lie on one edge and their chords are in the order of
  the direction of the edge.
-/

open ChordDiagram

namespace Kontsevich

namespace LinkInvariance

variable {c m k : ℕ}

/-- The place of a foot lies strictly inside the interval of its edge. -/
theorem footCoord_sub_rank_mem (up : Fin c → Bool) (rank : Fin c → ℕ) {m j : ℕ} (hj : j < m)
    (e : Fin c) :
    0 < footCoord up rank m j e - rank e ∧ footCoord up rank m j e - rank e < 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold footCoord
  split_ifs
  · rw [add_sub_cancel_left]
    exact ⟨div_pos (by linarith) hm, (div_lt_one hm).mpr (by linarith)⟩
  · rw [add_sub_cancel_left]
    exact ⟨div_pos (by linarith) hm, (div_lt_one hm).mpr (by linarith)⟩

/-- The places of the feet of two chords come in the order of the circle: first the edge of
smaller rank, and on one edge the chords in the order of the direction of the edge.  Here the
two edges are supposed to be equal when they have the same rank, as are two edges of one
component. -/
theorem footCoord_le_footCoord_iff (up : Fin c → Bool) (rank : Fin c → ℕ) {m j j' : ℕ}
    (hj : j < m) (hj' : j' < m) {e e' : Fin c} (hee' : rank e = rank e' → e = e') :
    footCoord up rank m j e ≤ footCoord up rank m j' e' ↔
      rank e < rank e' ∨ (e = e' ∧ if up e then j' ≤ j else j ≤ j') := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 := footCoord_sub_rank_mem up rank hj e
  have h2 := footCoord_sub_rank_mem up rank hj' e'
  rcases lt_trichotomy (rank e) (rank e') with hlt | heq | hgt
  · have hc : (rank e : ℝ) + 1 ≤ rank e' := by exact_mod_cast hlt
    simp only [hlt, true_or, iff_true]
    linarith
  · have he := hee' heq
    subst he
    simp only [lt_irrefl, false_or, true_and]
    unfold footCoord
    by_cases hu : up e
    · simp only [hu, if_true]
      rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hm]
      constructor
      · intro h
        have : (j' : ℝ) ≤ j := by linarith
        exact_mod_cast this
      · intro h
        have : (j' : ℝ) ≤ j := by exact_mod_cast h
        linarith
    · simp only [hu, Bool.false_eq_true, if_false]
      rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hm]
      constructor
      · intro h
        have : (j : ℝ) ≤ j' := by linarith
        exact_mod_cast this
      · intro h
        have : (j : ℝ) ≤ j' := by exact_mod_cast h
        linarith
  · have hc : (rank e' : ℝ) + 1 ≤ rank e := by exact_mod_cast hgt
    have hne : ¬ rank e < rank e' := not_lt.mpr hgt.le
    have hne' : e ≠ e' := fun h => hgt.ne' (congrArg rank h)
    simp only [hne, hne', false_and, or_self, iff_false, not_le]
    linarith

/-- The place of a foot comes strictly before another when its edge has the smaller rank, or
when both lie on one edge and their chords are in the strict order of the direction of the
edge. -/
theorem footCoord_lt_footCoord (up : Fin c → Bool) (rank : Fin c → ℕ) {m j j' : ℕ}
    (hj : j < m) (hj' : j' < m) {e e' : Fin c}
    (h : rank e < rank e' ∨ (e = e' ∧ if up e then j' < j else j < j')) :
    footCoord up rank m j e < footCoord up rank m j' e' := by
  rw [← not_le]
  rcases h with h | ⟨rfl, h⟩
  · rw [footCoord_le_footCoord_iff up rank hj' hj fun h' => absurd h'.symm h.ne]
    rintro (h' | ⟨h', -⟩)
    · exact absurd h (not_lt.mpr h'.le)
    · exact absurd (congrArg rank h') h.ne'
  · rw [footCoord_le_footCoord_iff up rank hj' hj fun _ => rfl]
    rintro (h' | ⟨-, h'⟩)
    · exact lt_irrefl _ h'
    · split_ifs at h h' <;> omega

end LinkInvariance

end Kontsevich
