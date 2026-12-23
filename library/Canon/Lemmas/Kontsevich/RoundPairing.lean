/-
Pairings of the round unknot: every one of them has an isolated chord.
-/
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.ChordDiagram.IsolatedEndpoints

/-!
# Pairings of the round unknot

A pairing of a link chooses a horizontal chord at each of finitely many heights. On the round
unknot, a circle in a vertical plane, the chords of a pairing do not cross one another, so that
the chord diagram of every pairing has an isolated chord.

* `Kontsevich.foot_notMem_Icc_of_lt_of_nonneg`, `Kontsevich.foot_notMem_Icc_of_lt_of_neg`: the
  points of a lower level do not lie on the upper arc cut off by a level, nor those of a higher
  level on the lower arc.
* `Kontsevich.roundUnknot_pairing_hasIsolatedChord`: the chord diagram of a pairing of the round
  unknot at one or more regular levels has an isolated chord.
-/

namespace Kontsevich

open ChordDiagram

/-- Below a level `b ≥ 0` of the unit circle, no point lies on the upper arc between the two
points of the level `b`. -/
theorem foot_notMem_Icc_of_lt_of_nonneg {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb0 : 0 ≤ b)
    (hb : b < 1) :
    upFoot a ∉ Set.Icc (upFoot b) (downFoot b) ∧ downFoot a ∉ Set.Icc (upFoot b) (downFoot b) := by
  have hpi := Real.pi_pos
  have hlt := Real.arcsin_lt_arcsin ha.le hab hb.le
  have hb' : 0 ≤ Real.arcsin b := Real.arcsin_nonneg.2 hb0
  have hbu : upFoot b = Real.arcsin b := by
    unfold upFoot
    rw [if_pos hb0]
  have hbd : downFoot b = Real.pi - Real.arcsin b := rfl
  have had : downFoot a = Real.pi - Real.arcsin a := rfl
  rw [hbu, hbd, had]
  constructor
  · rintro ⟨h1, h2⟩
    unfold upFoot at h1 h2
    split_ifs at h1 h2 with h0
    · linarith
    · have := Real.neg_pi_div_two_le_arcsin a
      linarith
  · rintro ⟨-, h2⟩
    linarith

/-- Above a level `a < 0` of the unit circle, no point lies on the lower arc between the two
points of the level `a`. -/
theorem foot_notMem_Icc_of_lt_of_neg {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb0 : b < 0) :
    upFoot b ∉ Set.Icc (downFoot a) (upFoot a) ∧ downFoot b ∉ Set.Icc (downFoot a) (upFoot a) := by
  have hpi := Real.pi_pos
  have hlt := Real.arcsin_lt_arcsin ha.le hab (by linarith)
  have hau : upFoot a = 2 * Real.pi + Real.arcsin a := by
    unfold upFoot
    rw [if_neg (by linarith)]
  have hbu : upFoot b = 2 * Real.pi + Real.arcsin b := by
    unfold upFoot
    rw [if_neg (by linarith)]
  have had : downFoot a = Real.pi - Real.arcsin a := rfl
  have hbd : downFoot b = Real.pi - Real.arcsin b := rfl
  rw [hau, hbu, had, hbd]
  constructor
  · rintro ⟨-, h2⟩
    linarith
  · rintro ⟨h1, -⟩
    linarith

/-- A pairing of the round unknot at one or more regular levels has an isolated chord: the chord
of the highest level if that level is not below the centre, the chord of the lowest level
otherwise. -/
theorem roundUnknot_pairing_hasIsolatedChord
    {m : ℕ} (hm : 0 < m) (τ : Fin m → ℝ) (hτ : StrictAnti τ) (hreg : ∀ j, -1 < τ j ∧ τ j < 1)
    (P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ))
    (hP : ∀ j, P j = if 0 ≤ τ j then ((0, upFoot (τ j)), (0, downFoot (τ j)))
      else ((0, downFoot (τ j)), (0, upFoot (τ j)))) :
    (ofEndpoints (fun j b => bif b then (P j).2 else (P j).1)).HasIsolatedChord := by
  have hfoot : ∀ j b, ((fun j b => bif b then (P j).2 else (P j).1) j b).2 = upFoot (τ j) ∨
      ((fun j b => bif b then (P j).2 else (P j).1) j b).2 = downFoot (τ j) := by
    intro j b
    simp only
    rw [hP j]
    split_ifs <;> cases b <;> simp
  by_cases h0 : 0 ≤ τ ⟨0, hm⟩
  · refine hasIsolatedChord_ofEndpoints _ ⟨0, hm⟩ 0 (s := upFoot (τ ⟨0, hm⟩))
      (t := downFoot (τ ⟨0, hm⟩)) ?_ ?_
      (upFoot_lt_downFoot h0 (hreg _).2) ?_
    · simp only [cond_false]
      rw [hP, if_pos h0]
    · simp only [cond_true]
      rw [hP, if_pos h0]
    · intro j' b hj' _
      have hlt : τ j' < τ ⟨0, hm⟩ := by
        apply hτ
        rcases j' with ⟨i, hi⟩
        have : i ≠ 0 := fun h => hj' (Fin.ext h)
        exact Fin.mk_lt_mk.2 (Nat.pos_of_ne_zero this)
      have key := foot_notMem_Icc_of_lt_of_nonneg (hreg j').1 hlt h0 (hreg _).2
      rcases hfoot j' b with h | h
      · rw [h]
        exact key.1
      · rw [h]
        exact key.2
  · have h0' : τ ⟨0, hm⟩ < 0 := not_le.1 h0
    have hneg : ∀ j, τ j < 0 := by
      intro j
      refine lt_of_le_of_lt (hτ.antitone ?_) h0'
      exact Fin.mk_le_mk.2 (Nat.zero_le _)
    have hl : m - 1 < m := by omega
    refine hasIsolatedChord_ofEndpoints _ ⟨m - 1, hl⟩ 0 (s := downFoot (τ ⟨m - 1, hl⟩))
      (t := upFoot (τ ⟨m - 1, hl⟩)) ?_ ?_
      (downFoot_lt_upFoot (hreg _).1 (hneg _)) ?_
    · simp only [cond_false]
      rw [hP, if_neg (not_le.2 (hneg _))]
    · simp only [cond_true]
      rw [hP, if_neg (not_le.2 (hneg _))]
    · intro j' b hj' _
      have hlt : τ ⟨m - 1, hl⟩ < τ j' := by
        apply hτ
        rcases j' with ⟨i, hi⟩
        have : i ≠ m - 1 := fun h => hj' (Fin.ext h)
        exact Fin.mk_lt_mk.2 (by omega)
      have key := foot_notMem_Icc_of_lt_of_neg (hreg _).1 hlt (hneg j')
      rcases hfoot j' b with h | h
      · rw [h]
        exact key.1
      · rw [h]
        exact key.2

end Kontsevich
