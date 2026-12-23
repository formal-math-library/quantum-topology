/-
The events at the two ends of a step of a drawn braid closure and the parities of its circles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylEventTables

/-!
# Events of a step

Two resolutions that differ at a letter only, with the same colours at all levels, have the same
events but for the pair of that letter, its merge point first, which is there if the colours are
positive.  So along paths that keep each event and join the two new points the circles with the
references and the change of the gauge are odd exactly for positive colours when the letter
becomes thick, and always even when it becomes smooth.

* `GlFoam.BraidDrawing.colouringEvents_step`: the events.
* `GlFoam.BraidDrawing.strandCircles_step`, `GlFoam.BraidDrawing.pairLetters_step`: the circles of
  each colour are kept, the pairs of colours gain that of the letter.
* `GlFoam.BraidDrawing.even_circles_unit`, `GlFoam.BraidDrawing.even_circles_counit`: the
  parities.
-/

namespace GlFoam

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {s t : (diagram w).State}
  {c : Fin w.length} (hoff : ∀ d, d ≠ c → wide w t d = wide w s d) (hs : wide w s c = false)
  (hc : wide w t c = true) {a : LevelColouring w N s} {b : LevelColouring w N t} (hab : a.1 = b.1)
  {i j : Fin N}

include hoff hs hc hab in
/-- **The events of a step.** -/
theorem colouringEvents_step (hij : i ≠ j) :
    ∃ P Q, colouringEvents w N s a i j = P ++ Q ∧
      colouringEvents w N t b i j = P ++
        (if IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) then
          [(false, c, false), (true, c, true)] else []) ++ Q := by
  have hstep := fun d => (isStep_iff w N s d _ _).2 (a.2.2 d)
  obtain ⟨A, B, hA, hA', hlev⟩ := exists_split_choicesOf (fun d => (w.get d).1.1) (wide w s)
    (wide w t) c a.1 hoff hs hc (letter_lt w) hstep
  have hkeep : a.1 c.succ = a.1 c.castSucc := by
    have := hstep c
    simpa [IsStep, hs] using this
  have key := levelEvents_unit i j (id : Fin w.length → Fin w.length) (ρ := id)
    (A := A.map fun d => ((w.get d).1.1, d)) (B := B.map fun d => ((w.get d).1.1, d))
    (bA := A.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc))
    (bB := B.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc)) (y := a.1 0) (letter_lt w c) c
    (by simp) (fun _ _ _ => rfl) hij
  simp only [List.map_map, Function.comp_def, hlev] at key
  simp only [colouringEvents, labelledWord, choicesOf, hA, hA', List.map_append, List.map_cons,
    ← hab, hkeep, ne_eq, not_true_eq_false, decide_false]
  simpa [mapEvents] using key

include hoff hs hc hab in
/-- **The circles of each colour are kept.** -/
theorem strandCircles_step (i : Fin N) :
    strandCircles i (wideWord w t) (b.1 0) (choicesOf (wide w t) b.1) =
      strandCircles i (wideWord w s) (a.1 0) (choicesOf (wide w s) a.1) := by
  obtain ⟨A, B, hA, hB, -⟩ := exists_split_choicesOf (fun d => (w.get d).1.1) (wide w s)
    (wide w t) c a.1 hoff hs hc (letter_lt w) fun d => (isStep_iff w N s d _ _).2 (a.2.2 d)
  have hkeep : a.1 c.succ = a.1 c.castSucc := by simpa [hs] using a.2.2 c
  have hperm : strandPerm (k := m) (wideWord w t) (choicesOf (wide w t) a.1) =
      strandPerm (wideWord w s) (choicesOf (wide w s) a.1) := by
    refine Equiv.ext fun p => congrFun (?_ : bottomLevel _ id _ = bottomLevel _ id _) p
    simp only [wideWord, presentLetters, choicesOf, hA, hB, List.map_append, List.map_cons]
    rw [bottomLevel_append _ _ _ _ _ (by simp), bottomLevel_append _ _ _ _ _ (by simp),
      bottomLevel, List.headD_cons, List.tail_cons, hkeep]
    simp [crossLevel]
  unfold strandCircles
  rw [← hab, hperm]

include hoff hs hc hab in
/-- **The pairs of colours gain that of the letter.** -/
theorem pairLetters_step (i j : Fin N) :
    pairLetters i j (wideWord w t) (b.1 0) (choicesOf (wide w t) b.1) =
      pairLetters i j (wideWord w s) (a.1 0) (choicesOf (wide w s) a.1) +
        if IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) ∨
          IsPositiveAt j i (w.get c).1.1 (a.1 c.castSucc) then 1 else 0 := by
  have h : ∀ (r : (diagram w).State) (x : LevelColouring w N r),
      pairLetters i j (wideWord w r) (x.1 0) (choicesOf (wide w r) x.1) =
        ∑ d, if wide w r d = true ∧ (IsPositiveAt i j (w.get d).1.1 (x.1 d.castSucc) ∨
          IsPositiveAt j i (w.get d).1.1 (x.1 d.castSucc)) then 1 else 0 := fun r x => by
    rw [← Finset.card_filter]
    exact pairLetters_choicesOf i j (fun d => (w.get d).1.1) (wide w r) (letter_lt w) x.1
      fun d => (isStep_iff w N r d _ _).2 (x.2.2 d)
  rw [h, h, ← hab, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  rw [Finset.sum_congr rfl fun d hd => by rw [hoff d (Finset.ne_of_mem_erase hd)]]
  simp [hs, hc, add_comm]

variable {Γ Γ' : PlaneWeb} {W : SlabFoam Γ Γ'} {y : Colouring N W.toFoam}
  {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}
  (hb : FoamBetween.IsFillable (W.bottomPigments y))
  (ht : FoamBetween.IsFillable (W.topPigments y)) (hR : SlabFoam.HasArcs y i j R)
  (hexit : ∀ u v, R u v → ∃ x, (x.2 = 0 ∨ x.2 = 1) ∧ Relation.EqvGen R u x)

include hoff hs hc hab hb ht hR hexit in
/-- **The parity of a unit.** -/
theorem even_circles_unit (hij : i ≠ j)
    (h₀ : IsEventLevel (colouringPoints w N s a i j)
      (y.startsAt i j 0) (y.endsAt i j 0))
    (h₁ : IsEventLevel (colouringPoints w N t b i j)
      (y.endsAt i j 1) (y.startsAt i j 1))
    (hkept : ∀ e ∈ colouringEvents w N s a i j,
      Relation.EqvGen R (eventPoint w e.2, 0) (eventPoint w e.2, 1))
    (hpair : IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) →
      Relation.EqvGen R (eventPoint w (c, false), 1) (eventPoint w (c, true), 1)) :
    Even ((y.openCircleCount i j (levelRefs w N s a i j) (levelRefs w N t b i j) : ℤ) +
      (levelRefs w N s a i j).card +
      (choiceGauge i j (labelledWord w t) (b.1 0) (choicesOf (wide w t) b.1) -
        choiceGauge i j (labelledWord w s) (a.1 0) (choicesOf (wide w s) a.1)) +
      if IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) then 1 else 0) := by
  obtain ⟨P, Q, hP, hQ⟩ := colouringEvents_step hoff hs hc hab hij
  by_cases hp : IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc)
  · rw [if_pos hp] at hQ ⊢
    simpa using even_circles_birth (ρ := id) (b := false) (x := (c, false)) (z := (c, true)) hb ht
      h₀ h₁ hR hexit ⟨P, Q, hP, by simpa [mapEvents] using hQ⟩ hkept (hpair hp)
  · rw [if_neg hp] at hQ ⊢
    simpa using even_circles_through (ρ := id) hb ht h₀ h₁ hR hexit
      (by simp [hP, hQ, mapEvents]) hkept

include hoff hs hc hab hb ht hR hexit in
/-- **The parity of a counit.** -/
theorem even_circles_counit (hij : i ≠ j)
    (h₀ : IsEventLevel (colouringPoints w N t b i j)
      (y.startsAt i j 0) (y.endsAt i j 0))
    (h₁ : IsEventLevel (colouringPoints w N s a i j)
      (y.endsAt i j 1) (y.startsAt i j 1))
    (hkept : ∀ e ∈ colouringEvents w N s a i j,
      Relation.EqvGen R (eventPoint w e.2, 0) (eventPoint w e.2, 1))
    (hpair : IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc) →
      Relation.EqvGen R (eventPoint w (c, false), 0) (eventPoint w (c, true), 0)) :
    Even ((y.openCircleCount i j (levelRefs w N t b i j) (levelRefs w N s a i j) : ℤ) +
      (levelRefs w N t b i j).card +
      (choiceGauge i j (labelledWord w s) (a.1 0) (choicesOf (wide w s) a.1) -
        choiceGauge i j (labelledWord w t) (b.1 0) (choicesOf (wide w t) b.1))) := by
  obtain ⟨P, Q, hP, hQ⟩ := colouringEvents_step hoff hs hc hab hij
  by_cases hp : IsPositiveAt i j (w.get c).1.1 (a.1 c.castSucc)
  · rw [if_pos hp] at hQ
    obtain ⟨n, hn⟩ := even_circles_death (ρ := id) (b := false) (x := (c, false))
      (z := (c, true)) hb ht h₀ h₁ hR hexit ⟨P, Q, hP, by simpa [mapEvents] using hQ⟩ hkept
      (hpair hp)
    exact ⟨n - 1, by simp only [Bool.false_eq_true, if_false] at hn; omega⟩
  · rw [if_neg hp, List.append_nil] at hQ
    simpa using even_circles_through (ρ := id) hb ht h₀ h₁ hR hexit
      (by simp [hP, hQ, mapEvents]) fun e he => hkept e (by rw [hP, ← hQ]; exact he)

end BraidDrawing

end GlFoam
