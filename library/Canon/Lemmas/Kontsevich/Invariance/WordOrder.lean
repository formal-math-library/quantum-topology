/-
The order of the feet of a word of chords between the edges of a closed curve.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordTip

/-!
# The order of the feet of a word of chords

The feet of a word of chords on the edges of a closed curve are placed on the circle by
`Kontsevich.Invariance.footCoord`.  Here we describe their order without real numbers and draw
the first consequences for the chord diagram of the word.

* `Kontsevich.Invariance.footCoord_le_footCoord_iff`: a foot comes before another when its edge
  comes first, or when they lie on one edge and their chords are in the order of the direction
  of the edge.
* `Kontsevich.Invariance.ofEndpoints_eq_wordDiagram`: chords on the circle whose feet come in
  the order of the feet of a word have the chord diagram of the word.
* `Kontsevich.Invariance.wordDiagram_update_swap`: exchanging the two ends of a chord of a word
  does not change the chord diagram of the word.
-/

open ChordDiagram

namespace Kontsevich

namespace Invariance

variable {c m : ℕ}

/-- The artificial feet of two chords on one edge come in the order of the circle. -/
theorem footCoord_le_footCoord_iff (up : Fin c → Bool) {m : ℕ} {j j' : ℕ} (hj : j < m)
    (hj' : j' < m) (e e' : Fin c) :
    footCoord up m j e ≤ footCoord up m j' e' ↔
      e < e' ∨ (e = e' ∧ if up e then j' ≤ j else j ≤ j') := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hjm' : (j' : ℝ) + 1 ≤ m := by exact_mod_cast hj'
  have frac : ∀ (i : ℕ) (f : Fin c), (i : ℝ) + 1 ≤ m →
      0 < footCoord up m i f - f ∧ footCoord up m i f - f < 1 := by
    intro i f hi
    unfold footCoord
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    split_ifs
    · rw [add_sub_cancel_left]
      exact ⟨div_pos (by linarith) hm, (div_lt_one hm).mpr (by linarith)⟩
    · rw [add_sub_cancel_left]
      exact ⟨div_pos (by linarith) hm, (div_lt_one hm).mpr (by linarith)⟩
  have h1 := frac j e hjm
  have h2 := frac j' e' hjm'
  rcases lt_trichotomy e e' with hlt | heq | hgt
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast hlt
    simp only [hlt, true_or, iff_true]
    linarith
  · subst heq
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
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast hgt
    have hne : ¬ e < e' := not_lt.mpr hgt.le
    have hne' : e ≠ e' := hgt.ne'
    simp only [hne, hne', false_and, or_self, iff_false, not_le]
    linarith

/-- A configuration of chords on the circle whose feet lie on the edges of a word, edge after
edge, on each edge in the order of the heights or against it according to the direction of the
edge, has the chord diagram of the word. -/
theorem ofEndpoints_eq_wordDiagram (up : Fin c → Bool) (w : Fin m → Fin c × Fin c)
    (x : Fin m → Bool → ℝ)
    (h : ∀ j b j' b', x j b ≤ x j' b' ↔
      (bif b then (w j).2 else (w j).1) < (bif b' then (w j').2 else (w j').1) ∨
        ((bif b then (w j).2 else (w j).1) = (bif b' then (w j').2 else (w j').1) ∧
          if up (bif b then (w j).2 else (w j).1) then j' ≤ j else j ≤ j')) :
    ofEndpoints (fun j b => ((0 : Fin 1), x j b)) = wordDiagram up w := by
  unfold wordDiagram
  refine ofEndpoints_congr (fun _ _ => rfl) fun j b j' b' _ => ?_
  show x j b ≤ x j' b' ↔ footCoord up m j _ ≤ footCoord up m j' _
  rw [h, footCoord_le_footCoord_iff up j.2 j'.2]
  simp only [Fin.val_fin_le]

/-- Exchanging the two ends of a chord of a word does not change the diagram of the word. -/
theorem wordDiagram_update_swap (up : Fin c → Bool) (w : Fin m → Fin c × Fin c)
    (hw : ∀ i, (w i).1 ≠ (w i).2) (j : Fin m) :
    wordDiagram up (Function.update w j ((w j).2, (w j).1)) = wordDiagram up w := by
  have h := ofEndpoints_relabel
    (fun i b => ((0 : Fin 1), footCoord up m i (bif b then (w i).2 else (w i).1)))
    (wordFeet_injective up w hw) 1 (fun i => decide (i = j))
  unfold wordDiagram
  rw [← h]
  congr 1
  funext i b
  by_cases hi : i = j
  · subst hi
    cases b <;> simp
  · cases b <;> simp [hi]

end Invariance

end Kontsevich
