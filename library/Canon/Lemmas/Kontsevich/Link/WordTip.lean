/-
Gauss words of link pictures: a chord at a critical point with nothing nearer to it is isolated.
-/
import Canon.Lemmas.Kontsevich.Link.Order
import Canon.Lemmas.Kontsevich.Invariance.WordTip

/-!
# Chords at a critical point of a link picture

In the chord diagram of a word of pairs of edges of a link picture
(`Kontsevich.LinkInvariance.wordDiagram`) the feet on the edge `e` lie on the circle of the
component of `e`, at the coordinates `footCoord up rank m j e`, strictly between the place of
`e` in the list of its component and the next place, in the order in which the oriented
component meets them.  Let the chord `j` join the edge `e` and the next edge of its component,
the two edges at the critical point number `e`.  If no chord nearer to the critical point
touches one of these two edges, the foot of `j` is the last foot on `e` and the first foot on
the next edge, so that the two feet of `j` are neighbours on their circle and the chord is
isolated.  Hence in a diagram without isolated chord every such chord has a guard.

## Main results

* `Kontsevich.LinkInvariance.wordFeet_injective`: the feet of a word are pairwise different.
* `Kontsevich.LinkInvariance.hasIsolatedChord_wordDiagram_of_tip`
* `Kontsevich.LinkInvariance.exists_guard_of_not_hasIsolatedChord`
-/

open ChordDiagram

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance LinkPicture

variable {c m k : ℕ}

/-- The coordinate of a foot on the edge `e` lies strictly between the place of `e` and the
next place. -/
theorem footCoord_mem (up : Fin c → Bool) (rank : Fin c → ℕ) {j : ℕ} (hj : j < m) (e : Fin c) :
    (rank e : ℝ) < footCoord up rank m j e ∧ footCoord up rank m j e < (rank e : ℝ) + 1 := by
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
theorem footCoord_lt_iff (up : Fin c → Bool) (rank : Fin c → ℕ) (m i j : ℕ) (e : Fin c) :
    footCoord up rank m i e < footCoord up rank m j e ↔ if up e then j < i else i < j := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold footCoord
  rw [add_lt_add_iff_left]
  split_ifs
  · rw [div_lt_div_iff_of_pos_right hm, sub_lt_sub_iff_left, Nat.cast_lt]
  · rw [div_lt_div_iff_of_pos_right hm, add_lt_add_iff_right, Nat.cast_lt]

/-- Two feet with the same coordinate lie on edges at the same place of their lists. -/
theorem rank_eq_of_footCoord_eq (up : Fin c → Bool) (rank : Fin c → ℕ) {i i' : ℕ} (hi : i < m)
    (hi' : i' < m) {e e' : Fin c} (h : footCoord up rank m i e = footCoord up rank m i' e') :
    rank e = rank e' := by
  have h1 := footCoord_mem up rank hi e
  have h2 := footCoord_mem up rank hi' e'
  have h3 : ((rank e : ℕ) : ℝ) < ((rank e' : ℕ) : ℝ) + 1 := by linarith
  have h4 : ((rank e' : ℕ) : ℝ) < ((rank e : ℕ) : ℝ) + 1 := by linarith
  have h5 : rank e < rank e' + 1 := by exact_mod_cast h3
  have h6 : rank e' < rank e + 1 := by exact_mod_cast h4
  omega

/-- Two feet on one edge with the same coordinate belong to the same chord. -/
theorem eq_of_footCoord_eq (up : Fin c → Bool) (rank : Fin c → ℕ) {i i' : ℕ} {e : Fin c}
    (h : footCoord up rank m i e = footCoord up rank m i' e) : i = i' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exfalso
    by_cases hu : up e
    · have := (footCoord_lt_iff up rank m i' i e).2 (by rw [if_pos hu]; exact hlt)
      linarith
    · have := (footCoord_lt_iff up rank m i i' e).2 (by rw [if_neg hu]; exact hlt)
      linarith
  · exact heq
  · exfalso
    by_cases hu : up e
    · have := (footCoord_lt_iff up rank m i i' e).2 (by rw [if_pos hu]; exact hgt)
      linarith
    · have := (footCoord_lt_iff up rank m i' i e).2 (by rw [if_neg hu]; exact hgt)
      linarith

/-- Two feet on one component with the same coordinate lie on the same edge and belong to the
same chord. -/
theorem footCoord_injective {M : LinkPicture k}
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) {i i' : ℕ} (hi : i < m) (hi' : i' < m)
    {e e' : Fin M.c} (hc : M.comp e = M.comp e')
    (h : footCoord M.up M.rank m i e = footCoord M.up M.rank m i' e') : e = e' ∧ i = i' := by
  have he : e = e' :=
    eq_of_comp_eq_of_rank_eq hmem hc (rank_eq_of_footCoord_eq M.up M.rank hi hi' h)
  subst he
  exact ⟨rfl, eq_of_footCoord_eq M.up M.rank h⟩

/-- The feet of the chords of a word whose chords join different edges are pairwise
different. -/
theorem wordFeet_injective {M : LinkPicture k} (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ i, (w i).1 ≠ (w i).2) (j : Fin m) (s : Bool)
    (j' : Fin m) (s' : Bool)
    (h : (M.comp (bif s then (w j).2 else (w j).1),
        footCoord M.up M.rank m j (bif s then (w j).2 else (w j).1)) =
      (M.comp (bif s' then (w j').2 else (w j').1),
        footCoord M.up M.rank m j' (bif s' then (w j').2 else (w j').1))) :
    j = j' ∧ s = s' := by
  obtain ⟨he, hjj⟩ := footCoord_injective hmem j.2 j'.2 (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have hjj' : j = j' := Fin.ext hjj
  subst hjj'
  refine ⟨rfl, ?_⟩
  cases s <;> cases s'
  · rfl
  · exact absurd he (hw j)
  · exact absurd he.symm (hw j)
  · rfl

/-- A chord that joins the two edges at a critical point is isolated when no chord nearer to
the critical point has a foot on one of these two edges: its feet are the last foot on the
first edge and the first foot on the next edge, so they are neighbours on the circle of the
component. -/
theorem hasIsolatedChord_wordDiagram_of_tip {M : LinkPicture k}
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) (hnd : ∀ i, (M.order i).Nodup)
    (w : Fin m → Fin M.c × Fin M.c) (e : Fin M.c) (j : Fin m)
    (halt : M.up (M.succ e) = !M.up e)
    (hj : w j = (e, M.succ e) ∨ w j = (M.succ e, e))
    (hfree : ∀ i, (if M.up e then i < j else j < i) →
      (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ M.succ e ∧ (w i).2 ≠ M.succ e)
    (hw : ∀ i, (w i).1 ≠ (w i).2) :
    (wordDiagram M.up M.comp M.rank w).HasIsolatedChord := by
  -- the foot `b` of the chord `j` lies on `e`, the other one on the next edge
  obtain ⟨b, hb1, hb2⟩ : ∃ b : Bool, (bif b then (w j).2 else (w j).1) = e ∧
      (bif !b then (w j).2 else (w j).1) = M.succ e := by
    rcases hj with h | h
    · exact ⟨false, by rw [h]; rfl, by rw [h]; rfl⟩
    · exact ⟨true, by rw [h]; rfl, by rw [h]; rfl⟩
  have hne : e ≠ M.succ e := by
    intro h
    rcases hj with h' | h'
    · exact hw j (by rw [h']; exact h)
    · exact hw j (by rw [h']; exact h.symm)
  -- the chords that touch one of the two edges are on the far side of `j`
  have hfar : ∀ i, i ≠ j →
      ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = M.succ e ∨ (w i).2 = M.succ e) →
      if M.up e then (j : ℕ) < i else (i : ℕ) < j := by
    intro i hij ht
    by_cases hu : M.up e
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
      footCoord M.up M.rank m i e < footCoord M.up M.rank m j e := by
    intro i hij ht
    rw [footCoord_lt_iff]
    exact hfar i hij (by tauto)
  -- the other feet on the next edge come after the foot of `j`
  have hafter : ∀ i, i ≠ j → ((w i).1 = M.succ e ∨ (w i).2 = M.succ e) →
      footCoord M.up M.rank m j (M.succ e) < footCoord M.up M.rank m i (M.succ e) := by
    intro i hij ht
    rw [footCoord_lt_iff, halt]
    have h4 := hfar i hij (by tauto)
    by_cases hu : M.up e
    · rw [if_pos hu] at h4
      simpa [hu] using h4
    · rw [if_neg hu] at h4
      simpa [hu] using h4
  have hx := footCoord_mem M.up M.rank j.2 e
  have hx' := footCoord_mem M.up M.rank j.2 (M.succ e)
  have hcomp := comp_succ hmem hnd e
  have hval := rank_succ hmem hnd e
  have hinj := wordFeet_injective hmem w hw
  -- an edge of the component is determined by its place
  have hplace : ∀ g : Fin M.c, M.comp g = M.comp e →
      (M.rank g = M.rank e → g = e) ∧ (M.rank g = M.rank (M.succ e) → g = M.succ e) :=
    fun g hg => ⟨fun hr => eq_of_comp_eq_of_rank_eq hmem hg hr,
      fun hr => eq_of_comp_eq_of_rank_eq hmem (hg.trans hcomp.symm) hr⟩
  have hfoot : ∀ (i : Fin m) (b' : Bool), ∃ g : Fin M.c,
      (bif b' then (w i).2 else (w i).1) = g ∧ (g = (w i).1 ∨ g = (w i).2) := by
    intro i b'
    cases b'
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr rfl⟩
  unfold wordDiagram
  by_cases hlast : M.rank e + 1 = (M.order (M.comp e)).length
  · -- after the last edge comes the first edge: the two feet are the first and the last one
    rw [if_pos hlast] at hval
    have hcast : ((M.rank (M.succ e) : ℕ) : ℝ) = 0 := by
      rw [hval]
      simp
    have he1 : (1 : ℝ) ≤ (M.rank e : ℝ) := by
      have h0 : M.rank e ≠ 0 := fun h0 => hne ((hplace e rfl).2 (by rw [hval, h0]))
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    refine hasIsolatedChord_of_feet_of_forall_mem_Ioo _ hinj j (M.comp e) (!b)
      (s := footCoord M.up M.rank m j (M.succ e)) (t := footCoord M.up M.rank m j e) ?_ ?_ ?_ ?_
    · rw [hb2, hcomp]
    · rw [Bool.not_not, hb1]
    · linarith [hx.1, hx'.2]
    · intro i b' hij hci
      change footCoord M.up M.rank m i (bif b' then (w i).2 else (w i).1) ∈ Set.Ioo _ _
      have hci' : M.comp (bif b' then (w i).2 else (w i).1) = M.comp e := hci
      obtain ⟨g, hg, hgi⟩ := hfoot i b'
      rw [hg] at hci' ⊢
      have hy := footCoord_mem M.up M.rank i.2 g
      by_cases h1 : g = e
      · rw [h1] at hgi hy ⊢
        exact ⟨by linarith [hy.1, hx'.2], hbefore i hij (by tauto)⟩
      · by_cases h2 : g = M.succ e
        · rw [h2] at hgi hy ⊢
          exact ⟨hafter i hij (by tauto), by linarith [hy.2, hx.1]⟩
        · have hg0 : M.rank g ≠ 0 := fun h0 => h2 ((hplace g hci').2 (by rw [hval, h0]))
          have hgl : M.rank g ≠ M.rank e := fun h0 => h1 ((hplace g hci').1 h0)
          have hglt : M.rank g < (M.order (M.comp e)).length := by
            rw [← hci']
            exact rank_lt_length hmem g
          have h3 : (1 : ℝ) ≤ (M.rank g : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hg0
          have h4 : (M.rank g : ℝ) + 1 ≤ (M.rank e : ℝ) := by
            have h5 : M.rank g + 1 ≤ M.rank e := by omega
            exact_mod_cast h5
          exact ⟨by linarith [hy.1, hx'.2], by linarith [hy.2, hx.1]⟩
  · -- the next edge is at the next place: no foot lies between the two feet
    rw [if_neg hlast] at hval
    have hcast : ((M.rank (M.succ e) : ℕ) : ℝ) = (M.rank e : ℝ) + 1 := by
      rw [hval]
      push_cast
      ring
    refine hasIsolatedChord_of_feet _ hinj j (M.comp e) b
      (s := footCoord M.up M.rank m j e) (t := footCoord M.up M.rank m j (M.succ e)) ?_ ?_ ?_ ?_
    · rw [hb1]
    · rw [hb2, hcomp]
    · linarith [hx.2, hx'.1]
    · intro i b' hij hci
      change footCoord M.up M.rank m i (bif b' then (w i).2 else (w i).1) ∉ Set.Icc _ _
      have hci' : M.comp (bif b' then (w i).2 else (w i).1) = M.comp e := hci
      obtain ⟨g, hg, hgi⟩ := hfoot i b'
      rw [hg] at hci' ⊢
      have hy := footCoord_mem M.up M.rank i.2 g
      intro hmem'
      by_cases h1 : g = e
      · rw [h1] at hgi hmem'
        have h5 := hbefore i hij (by tauto)
        linarith [hmem'.1]
      · by_cases h2 : g = M.succ e
        · rw [h2] at hgi hmem'
          have h5 := hafter i hij (by tauto)
          linarith [hmem'.2]
        · have hgl : M.rank g ≠ M.rank e := fun h0 => h1 ((hplace g hci').1 h0)
          have hgr : M.rank g ≠ M.rank e + 1 := fun h0 => h2 ((hplace g hci').2 (by rw [hval, h0]))
          rcases Nat.lt_or_ge (M.rank g) (M.rank e) with hlt | hge
          · have h4 : (M.rank g : ℝ) + 1 ≤ (M.rank e : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hlt
            linarith [hy.2, hx.1, hmem'.1]
          · have h4 : (M.rank e : ℝ) + 2 ≤ (M.rank g : ℝ) := by
              have h5 : M.rank e + 2 ≤ M.rank g := by omega
              exact_mod_cast h5
            linarith [hy.1, hx'.2, hmem'.2]

/-- In a word whose diagram has no isolated chord, a chord that joins the two edges at a
critical point has a guard: a chord nearer to the critical point that has a foot on one of the
two edges and does not join them. -/
theorem exists_guard_of_not_hasIsolatedChord {M : LinkPicture k}
    (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i) (hnd : ∀ i, (M.order i).Nodup)
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ i, (w i).1 ≠ (w i).2)
    (h : ¬ (wordDiagram M.up M.comp M.rank w).HasIsolatedChord) (e : Fin M.c) (j : Fin m)
    (halt : M.up (M.succ e) = !M.up e)
    (hj : w j = (e, M.succ e) ∨ w j = (M.succ e, e)) :
    ∃ i, (if M.up e then i < j else j < i) ∧
      ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = M.succ e ∨ (w i).2 = M.succ e) ∧
      ¬ (w i = (e, M.succ e) ∨ w i = (M.succ e, e)) := by
  -- induction on the number of chords between `j` and the critical point
  induction hn : (if M.up e then (j : ℕ) else m - (j : ℕ)) using Nat.strong_induction_on
    generalizing j with
  | _ n ih =>
    -- some chord nearer to the critical point touches one of the two edges
    obtain ⟨i, hi, hti⟩ : ∃ i, (if M.up e then i < j else j < i) ∧
        ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = M.succ e ∨ (w i).2 = M.succ e) := by
      by_contra hcon
      refine h (hasIsolatedChord_wordDiagram_of_tip hmem hnd w e j halt hj (fun i hi => ?_) hw)
      by_contra hcon'
      exact hcon ⟨i, hi, by tauto⟩
    by_cases hi' : w i = (e, M.succ e) ∨ w i = (M.succ e, e)
    · -- it joins the two edges itself: take its guard
      have hlt : (if M.up e then (i : ℕ) else m - (i : ℕ)) < n := by
        rw [← hn]
        by_cases hu : M.up e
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
      by_cases hu : M.up e
      · rw [if_pos hu] at hi hi'1 ⊢
        exact hi'1.trans hi
      · rw [if_neg hu] at hi hi'1 ⊢
        exact hi.trans hi'1
    · exact ⟨i, hi, hti, hi'⟩

end LinkInvariance

end Kontsevich

end
