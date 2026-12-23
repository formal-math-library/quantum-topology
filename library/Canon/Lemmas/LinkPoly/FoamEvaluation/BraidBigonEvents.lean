/-
The events at the two ends of a bigon of a drawn braid closure and the parities of its circles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonLevels
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepEvents

/-!
# Events of a bigon

A colouring with two thick rows of one letter comes from one with the first alone by a choice to
exchange between the rows.  Its events are those of the latter, the split point of the first row
renamed to that of the last, and the pair of the split point of the first and the merge point of
the last if the colours between the rows are positive.  So along paths that keep the events and
join the new points the circles with references and gauges are always even when the letter is
split, and odd exactly for positive colours when two rows merge.

* `GlFoam.BraidDrawing.bigonRename`: the renaming of the events.
* `GlFoam.BraidDrawing.IsBigon.colouringEvents_bigon`: the events.
* `GlFoam.BraidDrawing.IsBigon.even_circles_split`, `IsBigon.even_circles_merge`: the parities.
-/

namespace GlFoam

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r r' : (diagram w).State}
  {c c' : Fin w.length}

variable (c c') in
/-- Events of the one row as events of the two: the split point of the first is that of the
last. -/
def bigonRename (x : Fin w.length × Bool) : Fin w.length × Bool :=
  if x = (c, true) then (c', true) else x

namespace IsBigon

variable (h : IsBigon w r r' c c') (a : LevelColouring w N r) (s : Bool) {i j : Fin N}

include h

/-- **The events of a bigon.** -/
theorem colouringEvents_bigon (hij : i ≠ j) :
    ∃ P Q, colouringEvents w N r a i j = P ++ Q ∧
      colouringEvents w N r' (h.bigonEquiv (a, s)) i j = mapEvents (bigonRename c c') P ++
        (if IsPositiveAt i j (w.get c).1.1 ((h.bigonEquiv (a, s)).1 c.succ) then
          [(true, c, true), (false, c', false)] else []) ++ mapEvents (bigonRename c c') Q := by
  have hcc : c.1 < c'.1 := h.lt
  have hstep := fun d => (isStep_iff w N r d _ _).2 (a.2.2 d)
  obtain ⟨A₀, B, hA₀, hA₀', hlev⟩ := exists_split_choicesOf (fun d => (w.get d).1.1) (wide w r)
    (wide w r') c' a.1 (fun d hd => h.wide_eq hd) h.last h.last' (letter_lt w) hstep
  have hsorted : (A₀ ++ c' :: B).Pairwise (· < ·) :=
    hA₀' ▸ (List.pairwise_lt_finRange _).filter _
  obtain ⟨hA₀s, hBs, hAB⟩ := List.pairwise_append.1 hsorted
  have hcB : ∀ d ∈ B, c' < d := (List.pairwise_cons.1 hBs).1
  have hcA : c ∈ A₀ := by
    have : c ∈ A₀ ++ c' :: B := hA₀' ▸ List.mem_filter.2 ⟨List.mem_finRange c, h.first'⟩
    rcases List.mem_append.1 this with e | e
    · exact e
    · rcases List.mem_cons.1 e with e | e
      · exact absurd e h.lt.ne
      · exact absurd (hcB c e) h.lt.asymm
  obtain ⟨A, M, rfl⟩ := List.append_of_mem hcA
  obtain ⟨-, hcM, hAcM⟩ := List.pairwise_append.1 hA₀s
  have hMlt : ∀ d ∈ M, c < d ∧ d < c' := fun d hd => ⟨(List.pairwise_cons.1 hcM).1 d hd,
    hAB d (List.mem_append_right _ (List.mem_cons_of_mem _ hd)) c' (List.mem_cons_self ..)⟩
  have hAlt : ∀ d ∈ A, d < c := fun d hd => hAcM d hd c (List.mem_cons_self ..)
  have hMfar : ∀ d ∈ M, (w.get d).1.1 + 1 < m ∧
      ((w.get c).1.1 + 1 < (w.get d).1.1 ∨ (w.get d).1.1 + 1 < (w.get c).1.1) := fun d hd => by
    have hw : wide w r d = true := by
      have : d ∈ (List.finRange w.length).filter (wide w r) := by
        rw [hA₀]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hd))
      exact (List.mem_filter.1 this).2
    exact ⟨letter_lt w d, h.letter_far (hMlt d hd).1 (hMlt d hd).2 hw⟩
  set b := h.bigonEquiv (a, s) with hb
  have hba : ∀ l, b.1 l = middleSwap w c c' s a.1 l := fun _ => rfl
  obtain ⟨-, hc', hfirst⟩ := h.choices_bigon a s
  -- the table
  set f := (id : Fin w.length → Fin w.length)
  have hmapne : ∀ d ∈ A ++ (M ++ B), d ≠ c := by
    intro d hd e
    subst e
    rcases List.mem_append.1 hd with hd | hd
    · exact lt_irrefl _ (hAlt _ hd)
    rcases List.mem_append.1 hd with hd | hd
    · exact lt_irrefl _ (hMlt _ hd).1
    · exact absurd (hcB _ hd) h.lt.asymm
  have key := levelEvents_split_far i j f (ρ := bigonRename c c') (a := (w.get c).1.1)
    (A := A.map fun d => ((w.get d).1.1, d)) (M := M.map fun d => ((w.get d).1.1, d))
    (B := B.map fun d => ((w.get d).1.1, d)) (y := a.1 0)
    (bA := A.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc))
    (bM := M.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc))
    (bB := B.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc)) (l := c) (l₁ := c) (l₂ := c')
    (letter_lt w c) (by simp) (by simp)
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact hMfar d hd)
    (fun x hx b => by
      rw [← List.map_append, ← List.map_append] at hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      simp [bigonRename, f, hmapne d hd])
    (by simp [bigonRename]) (by simp [bigonRename])
    (decide (b.1 c.succ ≠ b.1 c.castSucc)) s hij
  rw [← hfirst] at key
  -- the level between the rows
  have hmidlevel : ∀ p : Fin m, (p : ℕ) = (w.get c).1.1 ∨ (p : ℕ) = (w.get c).1.1 + 1 →
      crossLevel (w.get c).1.1 (decide (b.1 c.succ ≠ b.1 c.castSucc)) (bottomLevel
        (((A.map fun d => ((w.get d).1.1, d)) ++ M.map fun d => ((w.get d).1.1, d)).map Prod.fst)
        (a.1 0) ((A.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc)) ++
          M.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc))) p = b.1 c.succ p := by
    intro p hp
    have hfar : ∀ x ∈ M.map fun d => (w.get d).1.1,
        (w.get c).1.1 + 1 < x ∨ x + 1 < (w.get c).1.1 := fun x hx => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact (hMfar d hd).2
    simp only [List.map_append, List.map_map, List.map_cons, Function.comp_def] at hlev ⊢
    rw [bottomLevel_append _ _ _ _ _ (by simp), bottomLevel, List.headD_cons, List.tail_cons,
      bottomLevel_crossLevel _ _ hfar] at hlev
    rw [bottomLevel_append _ _ _ _ _ (by simp)]
    set z := bottomLevel (M.map fun d => (w.get d).1.1)
      (bottomLevel (A.map fun d => (w.get d).1.1) (a.1 0)
        (A.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc)))
      (M.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc))
    have hz : z = crossLevel (w.get c).1.1 (decide (a.1 c.succ ≠ a.1 c.castSucc))
        (a.1 c'.castSucc) := by
      rw [← hlev, crossLevel_crossLevel]
    have hpc : p = lo w c ∨ p = hi w c := by simpa [lo, hi, Fin.ext_iff] using hp
    rw [hz, hfirst]
    have hswap : crossLevel (w.get c).1.1 (decide (b.1 c.succ ≠ b.1 c.castSucc))
        (crossLevel (w.get c).1.1 (xor (decide (b.1 c.succ ≠ b.1 c.castSucc)) s)
          (a.1 c'.castSucc)) = b.1 c'.castSucc := by
      have e : crossLevel (w.get c).1.1 s (a.1 c'.castSucc) = b.1 c'.castSucc := by
        simp only [hba, middleSwap, crossLevel, dif_pos (letter_lt w c)]
        cases s <;> simp [hcc, lo, hi]
      have h0 : ∀ z : Fin m → Fin N, crossLevel (w.get c).1.1 false z = z := fun z => by
        simp only [crossLevel, Bool.false_eq_true, if_false]
        split_ifs <;> rfl
      rw [← e]
      cases decide (b.1 c.succ ≠ b.1 c.castSucc) <;> cases s <;>
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, h0,
          crossLevel_crossLevel]
    rw [hswap]
    exact h.level_eq (.inr rfl) b hpc hcc le_rfl
  obtain ⟨P, Q, hP, hQ⟩ := key
  refine ⟨P, Q, ?_, ?_⟩
  · rw [← hP]
    simp only [colouringEvents, labelledWord, choicesOf, hA₀, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append]
  · rw [if_congr (isPositiveAt_congr i j hmidlevel) rfl rfl] at hQ
    rw [← hQ]
    simp only [colouringEvents, labelledWord, choicesOf, hA₀', List.map_append, List.map_cons,
      List.append_assoc, List.cons_append, hb, h.bigonEquiv_zero, hc', h.letter_eq, f, List.map_map,
      Function.comp_def, id_eq]
    rw [h.map_choices_bigon a s fun d hd => ⟨(hAlt d hd).ne, ((hAlt d hd).trans h.lt).ne⟩,
      h.map_choices_bigon a s fun d hd => ⟨(hMlt d hd).1.ne', (hMlt d hd).2.ne⟩,
      h.map_choices_bigon a s fun d hd => ⟨(h.lt.trans (hcB d hd)).ne', (hcB d hd).ne'⟩]

variable {Γ Γ' : PlaneWeb} {W : SlabFoam Γ Γ'} {y : Colouring N W.toFoam}
  {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}
  (hb : FoamBetween.IsFillable (W.bottomPigments y))
  (ht : FoamBetween.IsFillable (W.topPigments y)) (hR : SlabFoam.HasArcs y i j R)
  (hexit : ∀ u v, R u v → ∃ x, (x.2 = 0 ∨ x.2 = 1) ∧ Relation.EqvGen R u x)

include hb ht hR hexit in
/-- **The parity of a split.** -/
theorem even_circles_split (hij : i ≠ j)
    (h₀ : IsEventLevel (colouringPoints w N r a i j)
      (y.startsAt i j 0) (y.endsAt i j 0))
    (h₁ : IsEventLevel (colouringPoints w N r' (h.bigonEquiv (a, s)) i j)
      (y.endsAt i j 1) (y.startsAt i j 1))
    (hkept : ∀ e ∈ colouringEvents w N r a i j,
      Relation.EqvGen R (eventPoint w e.2, 0) (eventPoint w (bigonRename c c' e.2), 1))
    (hpair : IsPositiveAt i j (w.get c).1.1 ((h.bigonEquiv (a, s)).1 c.succ) →
      Relation.EqvGen R (eventPoint w (c, true), 1) (eventPoint w (c', false), 1)) :
    Even ((y.openCircleCount i j (levelRefs w N r a i j)
        (levelRefs w N r' (h.bigonEquiv (a, s)) i j) : ℤ) + (levelRefs w N r a i j).card +
      (choiceGauge i j (labelledWord w r') ((h.bigonEquiv (a, s)).1 0)
          (choicesOf (wide w r') (h.bigonEquiv (a, s)).1) -
        choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1))) := by
  obtain ⟨P, Q, hP, hQ⟩ := h.colouringEvents_bigon a s hij
  by_cases hp : IsPositiveAt i j (w.get c).1.1 ((h.bigonEquiv (a, s)).1 c.succ)
  · rw [if_pos hp] at hQ
    simpa using even_circles_birth (b := true) (x := (c, true)) (z := (c', false)) hb ht h₀ h₁ hR
      hexit ⟨P, Q, hP, hQ⟩ hkept (hpair hp)
  · rw [if_neg hp] at hQ
    exact even_circles_through hb ht h₀ h₁ hR hexit
      (by simpa [hP, mapEvents] using hQ) hkept

include hb ht hR hexit in
/-- **The parity of a merge.** -/
theorem even_circles_merge (hij : i ≠ j)
    (h₀ : IsEventLevel (colouringPoints w N r' (h.bigonEquiv (a, s)) i j)
      (y.startsAt i j 0) (y.endsAt i j 0))
    (h₁ : IsEventLevel (colouringPoints w N r a i j)
      (y.endsAt i j 1) (y.startsAt i j 1))
    (hkept : ∀ e ∈ colouringEvents w N r a i j,
      Relation.EqvGen R (eventPoint w (bigonRename c c' e.2), 0) (eventPoint w e.2, 1))
    (hpair : IsPositiveAt i j (w.get c).1.1 ((h.bigonEquiv (a, s)).1 c.succ) →
      Relation.EqvGen R (eventPoint w (c, true), 0) (eventPoint w (c', false), 0)) :
    Even ((y.openCircleCount i j (levelRefs w N r' (h.bigonEquiv (a, s)) i j)
        (levelRefs w N r a i j) : ℤ) + (levelRefs w N r' (h.bigonEquiv (a, s)) i j).card +
      (choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1) -
        choiceGauge i j (labelledWord w r') ((h.bigonEquiv (a, s)).1 0)
          (choicesOf (wide w r') (h.bigonEquiv (a, s)).1)) +
      if IsPositiveAt i j (w.get c).1.1 ((h.bigonEquiv (a, s)).1 c.succ) then 1 else 0) := by
  obtain ⟨P, Q, hP, hQ⟩ := h.colouringEvents_bigon a s hij
  by_cases hp : IsPositiveAt i j (w.get c).1.1 ((h.bigonEquiv (a, s)).1 c.succ)
  · rw [if_pos hp] at hQ ⊢
    simpa using even_circles_death (b := true) (x := (c, true)) (z := (c', false)) hb ht h₀ h₁ hR
      hexit ⟨P, Q, hP, hQ⟩ hkept (hpair hp)
  · rw [if_neg hp] at hQ ⊢
    have e : colouringEvents w N r' (h.bigonEquiv (a, s)) i j =
        mapEvents (bigonRename c c') (colouringEvents w N r a i j) := by
      simpa [hP, mapEvents] using hQ
    have join : ∀ {l : List (Bool × Fin w.length × Bool)}, (∀ x ∈ l, x ∈ P ++ Q) →
        List.Forall₂ (SlabFoam.IsJoined R)
          ((mapEvents (bigonRename c c') l).map fun e => (e.1, eventPoint w e.2))
          (l.map fun e => (e.1, eventPoint w e.2)) := by
      intro l hl
      induction l with
      | nil => exact .nil
      | cons x l ih =>
        exact .cons ⟨rfl, hkept x (hP ▸ hl x (List.mem_cons_self ..))⟩
          (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
    have := SlabFoam.even_openCircleCount_through hb ht h₀ h₁ hR hexit (by
      rw [colouringPoints, colouringPoints, e, hP]
      exact join fun _ hx => hx)
    simpa only [eventRefs_colouringPoints, eventGauge_colouringPoints, add_zero] using this

end IsBigon

end BraidDrawing

end GlFoam
