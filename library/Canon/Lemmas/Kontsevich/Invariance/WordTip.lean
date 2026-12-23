/-
Gauss words of pictures: a chord at a critical point with nothing nearer to it is isolated.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordDefs
import Mathlib.Logic.Equiv.Fin.Rotate
import Canon.Lemmas.ChordDiagram.IsolatedEndpoints
import Canon.Lemmas.ChordDiagram.EndpointsOrder

/-!
# Chords at a critical point

In the chord diagram of a word of pairs of edges (`Kontsevich.Invariance.wordDiagram`) the feet
on the edge `e` lie at the coordinates `footCoord up e j`, strictly between `e` and `e + 1`, in
the order in which the oriented knot meets them.  Let the chord `j` join the edge `e` and the
next edge, the two edges at the critical point number `e`.  If no chord nearer to the critical
point touches one of these two edges, the foot of `j` is the last foot on `e` and the first
foot on the next edge, so that the two feet of `j` are neighbours on the circle and the chord is
isolated.  Hence in a diagram without isolated chord every such chord has a guard.

## Main results

* `Kontsevich.Invariance.hasIsolatedChord_wordDiagram_of_tip`
* `Kontsevich.Invariance.exists_guard_of_not_hasIsolatedChord`
-/

open ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The coordinate of a foot on the edge `e` lies strictly between `e` and `e + 1`. -/
theorem footCoord_mem {c m : ℕ} (up : Fin c → Bool) {j : ℕ} (hj : j < m) (e : Fin c) :
    (e : ℝ) < footCoord up m j e ∧ footCoord up m j e < (e : ℝ) + 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hj' : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  unfold footCoord
  constructor
  · have : 0 < if up e then ((m : ℝ) - j) / (m + 1) else ((j : ℝ) + 1) / (m + 1) := by
      split_ifs
      · exact div_pos (by linarith) hm
      · exact div_pos (by linarith) hm
    linarith
  · have : (if up e then ((m : ℝ) - j) / (m + 1) else ((j : ℝ) + 1) / (m + 1)) < 1 := by
      split_ifs
      · rw [div_lt_one hm]
        linarith
      · rw [div_lt_one hm]
        linarith
    linarith

/-- On one edge the foot of the chord `i` comes before the foot of the chord `j` exactly when
`i` is the lower chord on an ascending edge, the higher chord on a descending edge. -/
theorem footCoord_lt_iff {c : ℕ} (up : Fin c → Bool) (m i j : ℕ) (e : Fin c) :
    footCoord up m i e < footCoord up m j e ↔ if up e then j < i else i < j := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold footCoord
  rw [add_lt_add_iff_left]
  split_ifs
  · rw [div_lt_div_iff_of_pos_right hm, sub_lt_sub_iff_left, Nat.cast_lt]
  · rw [div_lt_div_iff_of_pos_right hm, add_lt_add_iff_right, Nat.cast_lt]

/-- Two feet with the same coordinate lie on the same edge and belong to the same chord. -/
theorem footCoord_injective {c m : ℕ} (up : Fin c → Bool) {i i' : ℕ} (hi : i < m)
    (hi' : i' < m) {e e' : Fin c} (h : footCoord up m i e = footCoord up m i' e') :
    e = e' ∧ i = i' := by
  have h1 := footCoord_mem up hi e
  have h2 := footCoord_mem up hi' e'
  have he : e = e' := by
    apply Fin.ext
    have h3 : ((e : ℕ) : ℝ) < ((e' : ℕ) : ℝ) + 1 := by linarith
    have h4 : ((e' : ℕ) : ℝ) < ((e : ℕ) : ℝ) + 1 := by linarith
    have h5 : (e : ℕ) < (e' : ℕ) + 1 := by exact_mod_cast h3
    have h6 : (e' : ℕ) < (e : ℕ) + 1 := by exact_mod_cast h4
    omega
  subst he
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exfalso
    by_cases hu : up e
    · have := (footCoord_lt_iff up m i' i e).2 (by rw [if_pos hu]; exact hlt)
      linarith
    · have := (footCoord_lt_iff up m i i' e).2 (by rw [if_neg hu]; exact hlt)
      linarith
  · exact heq
  · exfalso
    by_cases hu : up e
    · have := (footCoord_lt_iff up m i i' e).2 (by rw [if_pos hu]; exact hgt)
      linarith
    · have := (footCoord_lt_iff up m i' i e).2 (by rw [if_neg hu]; exact hgt)
      linarith

/-- The feet of the chords of a word whose chords join different edges are pairwise
different. -/
theorem wordFeet_injective {c m : ℕ} (up : Fin c → Bool) (w : Fin m → Fin c × Fin c)
    (hw : ∀ i, (w i).1 ≠ (w i).2) (j : Fin m) (s : Bool) (j' : Fin m) (s' : Bool)
    (h : ((0 : Fin 1), footCoord up m j (bif s then (w j).2 else (w j).1)) =
      ((0 : Fin 1), footCoord up m j' (bif s' then (w j').2 else (w j').1))) :
    j = j' ∧ s = s' := by
  obtain ⟨he, hjj⟩ := footCoord_injective up j.2 j'.2 (Prod.mk.inj h).2
  have hjj' : j = j' := Fin.ext hjj
  subst hjj'
  refine ⟨rfl, ?_⟩
  cases s <;> cases s'
  · rfl
  · exact absurd he (hw j)
  · exact absurd he.symm (hw j)
  · rfl

/-- A chord whose two feet, in either order, are neighbours on a circle is isolated. -/
theorem hasIsolatedChord_of_feet {k m : ℕ} (E : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', E j s = E j' s' → j = j' ∧ s = s') (j : Fin m) (c : Fin k) (b : Bool)
    {s t : ℝ} (hs : E j b = (c, s)) (ht : E j (!b) = (c, t)) (hst : s < t)
    (h : ∀ j' b', j' ≠ j → (E j' b').1 = c → (E j' b').2 ∉ Set.Icc s t) :
    (ofEndpoints E).HasIsolatedChord := by
  cases b
  · exact hasIsolatedChord_ofEndpoints E j c hs ht hst h
  · rw [← ofEndpoints_swap_feet E hinj]
    exact hasIsolatedChord_ofEndpoints (fun j s => E j (!s)) j c hs ht hst
      fun j' b' hne hc => h j' (!b') hne hc

/-- A chord whose two feet, in either order, are the first and the last foot of a circle is
isolated. -/
theorem hasIsolatedChord_of_feet_of_forall_mem_Ioo {k m : ℕ} (E : Fin m → Bool → Fin k × ℝ)
    (hinj : ∀ j s j' s', E j s = E j' s' → j = j' ∧ s = s') (j : Fin m) (c : Fin k) (b : Bool)
    {s t : ℝ} (hs : E j b = (c, s)) (ht : E j (!b) = (c, t)) (hst : s < t)
    (h : ∀ j' b', j' ≠ j → (E j' b').1 = c → (E j' b').2 ∈ Set.Ioo s t) :
    (ofEndpoints E).HasIsolatedChord := by
  cases b
  · exact hasIsolatedChord_ofEndpoints_of_forall_mem_Ioo E j c hs ht hst h
  · rw [← ofEndpoints_swap_feet E hinj]
    exact hasIsolatedChord_ofEndpoints_of_forall_mem_Ioo (fun j s => E j (!s)) j c hs ht hst
      fun j' b' hne hc => h j' (!b') hne hc

/-- The number of the edge after `e`: it is `e + 1`, and `0` after the last edge. -/
theorem val_finRotate {c : ℕ} (e : Fin c) :
    ((finRotate c e : Fin c) : ℕ) = if (e : ℕ) + 1 = c then 0 else (e : ℕ) + 1 := by
  cases c with
  | zero => exact e.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : e = Fin.last n
    · rw [if_pos h, if_pos (by rw [h]; rfl)]
    · rw [if_neg h, if_neg]
      intro h'
      exact h (Fin.ext (by simpa using h'))

/-- A chord that joins the two edges at a critical point is isolated when no chord nearer to
the critical point has a foot on one of these two edges: its feet are the last foot on the
first edge and the first foot on the next edge, so they are neighbours on the circle. -/
theorem hasIsolatedChord_wordDiagram_of_tip {c m : ℕ} (up : Fin c → Bool)
    (w : Fin m → Fin c × Fin c) (e : Fin c) (j : Fin m)
    (halt : up (finRotate c e) = !up e)
    (hj : w j = (e, finRotate c e) ∨ w j = (finRotate c e, e))
    (hfree : ∀ i, (if up e then i < j else j < i) →
      (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ finRotate c e ∧ (w i).2 ≠ finRotate c e)
    (hw : ∀ i, (w i).1 ≠ (w i).2) :
    (wordDiagram up w).HasIsolatedChord := by
  -- the foot `b` of the chord `j` lies on `e`, the other one on the next edge
  obtain ⟨b, hb1, hb2⟩ : ∃ b : Bool, (bif b then (w j).2 else (w j).1) = e ∧
      (bif !b then (w j).2 else (w j).1) = finRotate c e := by
    rcases hj with h | h
    · exact ⟨false, by rw [h]; rfl, by rw [h]; rfl⟩
    · exact ⟨true, by rw [h]; rfl, by rw [h]; rfl⟩
  have hne : e ≠ finRotate c e := by
    intro h
    rcases hj with h' | h'
    · exact hw j (by rw [h']; exact h)
    · exact hw j (by rw [h']; exact h.symm)
  -- the chords that touch one of the two edges are on the far side of `j`
  have hfar : ∀ i, i ≠ j →
      ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = finRotate c e ∨ (w i).2 = finRotate c e) →
      if up e then (j : ℕ) < i else (i : ℕ) < j := by
    intro i hij ht
    by_cases hu : up e
    · rw [if_pos hu]
      by_contra hn
      have hlt : i < j := lt_of_le_of_ne (not_lt.1 hn) hij
      have h4 := hfree i (by rw [if_pos hu]; exact hlt)
      tauto
    · rw [if_neg hu]
      by_contra hn
      have hlt : j < i := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hij)
      have h4 := hfree i (by rw [if_neg hu]; exact hlt)
      tauto
  -- the other feet on `e` come before the foot of `j`
  have hbefore : ∀ i, i ≠ j → ((w i).1 = e ∨ (w i).2 = e) →
      footCoord up m i e < footCoord up m j e := by
    intro i hij ht
    rw [footCoord_lt_iff]
    exact hfar i hij (by tauto)
  -- the other feet on the next edge come after the foot of `j`
  have hafter : ∀ i, i ≠ j → ((w i).1 = finRotate c e ∨ (w i).2 = finRotate c e) →
      footCoord up m j (finRotate c e) < footCoord up m i (finRotate c e) := by
    intro i hij ht
    rw [footCoord_lt_iff, halt]
    have h4 := hfar i hij (by tauto)
    by_cases hu : up e
    · rw [if_pos hu] at h4
      simpa [hu] using h4
    · rw [if_neg hu] at h4
      simpa [hu] using h4
  have hx := footCoord_mem up j.2 e
  have hx' := footCoord_mem up j.2 (finRotate c e)
  have hval := val_finRotate e
  have hinj := wordFeet_injective up w hw
  have hfoot : ∀ (i : Fin m) (b' : Bool), ∃ g : Fin c,
      (bif b' then (w i).2 else (w i).1) = g ∧ (g = (w i).1 ∨ g = (w i).2) := by
    intro i b'
    cases b'
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr rfl⟩
  unfold wordDiagram
  by_cases hlast : (e : ℕ) + 1 = c
  · -- after the last edge comes the edge `0`: the two feet are the first and the last one
    rw [if_pos hlast] at hval
    have hcast : ((finRotate c e : Fin c) : ℝ) = 0 := by
      rw [hval]
      simp
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by
      have h0 : (e : ℕ) ≠ 0 := fun h0 => hne (Fin.ext (by rw [hval, h0]))
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    refine hasIsolatedChord_of_feet_of_forall_mem_Ioo _ hinj j 0 (!b)
      (s := footCoord up m j (finRotate c e)) (t := footCoord up m j e) ?_ ?_ ?_ ?_
    · change ((0 : Fin 1), footCoord up m j (bif !b then (w j).2 else (w j).1)) = _
      rw [hb2]
    · change ((0 : Fin 1), footCoord up m j (bif !!b then (w j).2 else (w j).1)) = _
      rw [Bool.not_not, hb1]
    · linarith [hx.1, hx'.2]
    · intro i b' hij _
      change footCoord up m i (bif b' then (w i).2 else (w i).1) ∈ Set.Ioo _ _
      obtain ⟨g, hg, hgi⟩ := hfoot i b'
      rw [hg]
      have hy := footCoord_mem up i.2 g
      by_cases h1 : g = e
      · rw [h1] at hgi hy ⊢
        exact ⟨by linarith [hy.1, hx'.2], hbefore i hij (by tauto)⟩
      · by_cases h2 : g = finRotate c e
        · rw [h2] at hgi hy ⊢
          exact ⟨hafter i hij (by tauto), by linarith [hy.2, hx.1]⟩
        · have hg0 : (g : ℕ) ≠ 0 := fun h0 => h2 (Fin.ext (by rw [hval, h0]))
          have hgl : (g : ℕ) ≠ (e : ℕ) := fun h0 => h1 (Fin.ext h0)
          have hglt : (g : ℕ) < c := g.2
          have h3 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hg0
          have h4 : (g : ℝ) + 1 ≤ (e : ℝ) := by
            have h5 : (g : ℕ) + 1 ≤ (e : ℕ) := by omega
            exact_mod_cast h5
          exact ⟨by linarith [hy.1, hx'.2], by linarith [hy.2, hx.1]⟩
  · -- the next edge has the number `e + 1`: no foot lies between the two feet
    rw [if_neg hlast] at hval
    have hcast : ((finRotate c e : Fin c) : ℝ) = (e : ℝ) + 1 := by
      rw [hval]
      push_cast
      ring
    refine hasIsolatedChord_of_feet _ hinj j 0 b
      (s := footCoord up m j e) (t := footCoord up m j (finRotate c e)) ?_ ?_ ?_ ?_
    · change ((0 : Fin 1), footCoord up m j (bif b then (w j).2 else (w j).1)) = _
      rw [hb1]
    · change ((0 : Fin 1), footCoord up m j (bif !b then (w j).2 else (w j).1)) = _
      rw [hb2]
    · linarith [hx.2, hx'.1]
    · intro i b' hij _
      change footCoord up m i (bif b' then (w i).2 else (w i).1) ∉ Set.Icc _ _
      obtain ⟨g, hg, hgi⟩ := hfoot i b'
      rw [hg]
      have hy := footCoord_mem up i.2 g
      intro hmem
      by_cases h1 : g = e
      · rw [h1] at hgi hmem
        have h5 := hbefore i hij (by tauto)
        linarith [hmem.1]
      · by_cases h2 : g = finRotate c e
        · rw [h2] at hgi hmem
          have h5 := hafter i hij (by tauto)
          linarith [hmem.2]
        · have hgl : (g : ℕ) ≠ (e : ℕ) := fun h0 => h1 (Fin.ext h0)
          have hgr : (g : ℕ) ≠ (e : ℕ) + 1 := fun h0 => h2 (Fin.ext (by rw [hval, h0]))
          rcases Nat.lt_or_ge (g : ℕ) (e : ℕ) with hlt | hge
          · have h4 : (g : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith [hy.2, hx.1, hmem.1]
          · have h4 : (e : ℝ) + 2 ≤ (g : ℝ) := by
              have h5 : (e : ℕ) + 2 ≤ (g : ℕ) := by omega
              exact_mod_cast h5
            linarith [hy.1, hx'.2, hmem.2]

/-- In a word whose diagram has no isolated chord, a chord that joins the two edges at a
critical point has a guard: a chord nearer to the critical point that has a foot on one of the
two edges and does not join them. -/
theorem exists_guard_of_not_hasIsolatedChord {c m : ℕ} (up : Fin c → Bool)
    (w : Fin m → Fin c × Fin c) (hw : ∀ i, (w i).1 ≠ (w i).2)
    (h : ¬ (wordDiagram up w).HasIsolatedChord) (e : Fin c) (j : Fin m)
    (halt : up (finRotate c e) = !up e)
    (hj : w j = (e, finRotate c e) ∨ w j = (finRotate c e, e)) :
    ∃ i, (if up e then i < j else j < i) ∧
      ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = finRotate c e ∨ (w i).2 = finRotate c e) ∧
      ¬ (w i = (e, finRotate c e) ∨ w i = (finRotate c e, e)) := by
  -- induction on the number of chords between `j` and the critical point
  induction hn : (if up e then (j : ℕ) else m - (j : ℕ)) using Nat.strong_induction_on
    generalizing j with
  | _ n ih =>
    -- some chord nearer to the critical point touches one of the two edges
    obtain ⟨i, hi, hti⟩ : ∃ i, (if up e then i < j else j < i) ∧
        ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = finRotate c e ∨ (w i).2 = finRotate c e) := by
      by_contra hcon
      refine h (hasIsolatedChord_wordDiagram_of_tip up w e j halt hj (fun i hi => ?_) hw)
      by_contra hcon'
      exact hcon ⟨i, hi, by tauto⟩
    by_cases hi' : w i = (e, finRotate c e) ∨ w i = (finRotate c e, e)
    · -- it joins the two edges itself: take its guard
      have hlt : (if up e then (i : ℕ) else m - (i : ℕ)) < n := by
        rw [← hn]
        by_cases hu : up e
        · rw [if_pos hu] at hi
          rw [if_pos hu, if_pos hu]
          exact hi
        · rw [if_neg hu] at hi
          rw [if_neg hu, if_neg hu]
          have h1 : (j : ℕ) < (i : ℕ) := hi
          have h2 : (i : ℕ) < m := i.2
          omega
      obtain ⟨i', hi'1, hi'2, hi'3⟩ := ih _ hlt i hi' rfl
      refine ⟨i', ?_, hi'2, hi'3⟩
      by_cases hu : up e
      · rw [if_pos hu] at hi hi'1 ⊢
        exact hi'1.trans hi
      · rw [if_neg hu] at hi hi'1 ⊢
        exact hi.trans hi'1
    · exact ⟨i, hi, hti, hi'⟩

end Invariance

end Kontsevich

end
