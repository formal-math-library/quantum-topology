/-
The rows, choices and circles of two coloured resolutions at the ends of a bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonChanges
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelData
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylEventTables

/-!
# The levels at the ends of a bigon

The present letters of two resolutions of a bigon are those before the first row, that row, the
distant letters between, the last row if it is thick, and those after.  A colouring with two thick
edges and the one with the first alone that it comes from choose alike away from the two rows, and
the choice at the single row is that of the two together.  So the strands of each colour make the
same circles and the two colours of the bigon meet at one thick edge more.

* `GlFoam.BraidDrawing.IsBigon.exists_rows`: the present letters.
* `GlFoam.BraidDrawing.IsBigon.choices_bigon`: the choices.
* `GlFoam.BraidDrawing.IsBigon.mono_levelData`, `GlFoam.BraidDrawing.IsBigon.bi_levelData`: the
  integers of the levels.
-/

namespace GlFoam

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {c c' : Fin w.length}
  {r r' : (diagram w).State}

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- The rows of a bigon have one letter. -/
theorem letter_eq : (w.get c').1.1 = (w.get c).1.1 := by
  simpa [lo, Fin.ext_iff] using h.lo_eq

/-- Thick rows between are distant letters. -/
theorem letter_far {d : Fin w.length} (h₁ : c < d) (h₂ : d < c') (hd : wide w r d = true) :
    (w.get c).1.1 + 1 < (w.get d).1.1 ∨ (w.get d).1.1 + 1 < (w.get c).1.1 := by
  obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ := h.far d h₁ h₂ hd
  simp only [lo, hi, ne_eq, Fin.ext_iff] at e₁ e₂ e₃ e₄
  omega

/-- **The present letters.** -/
theorem exists_rows : ∃ A M B : List (Fin w.length),
    A = ((List.finRange w.length).take c).filter (wide w r) ∧
    (List.finRange w.length).filter (wide w r) = A ++ c :: (M ++ B) ∧
    (List.finRange w.length).filter (wide w r') = A ++ c :: (M ++ c' :: B) ∧
    (∀ d ∈ A, d < c) ∧ (∀ d ∈ M, c < d ∧ d < c' ∧ wide w r d = true) ∧ ∀ d ∈ B, c' < d := by
  have hcut : List.finRange w.length =
      (List.finRange w.length).take c ++ c :: (List.finRange w.length).drop (c + 1) := by
    conv_lhs => rw [← List.take_append_drop c (List.finRange w.length)]
    rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange, Fin.cast_mk, Fin.eta]
  have hsorted := List.pairwise_lt_finRange w.length
  rw [hcut] at hsorted
  obtain ⟨-, hQ, hPQ⟩ := List.pairwise_append.1 hsorted
  obtain ⟨hcQ, hQ'⟩ := List.pairwise_cons.1 hQ
  have hc' : c' ∈ (List.finRange w.length).drop (c + 1) := by
    have := List.mem_finRange c'
    rw [hcut] at this
    rcases List.mem_append.1 this with e | e
    · exact absurd (hPQ c' e c List.mem_cons_self) h.lt.asymm
    · exact (List.mem_cons.1 e).resolve_left h.lt.ne'
  obtain ⟨Q, Q', hQQ⟩ := List.append_of_mem hc'
  rw [hQQ] at hcut hcQ hQ'
  obtain ⟨-, hQ₂, hQ₁⟩ := List.pairwise_append.1 hQ'
  have hP : ∀ d ∈ (List.finRange w.length).take c, d < c := fun d hd =>
    hPQ d hd c List.mem_cons_self
  have hM : ∀ d ∈ Q, c < d ∧ d < c' := fun d hd =>
    ⟨hcQ d (List.mem_append_left _ hd), hQ₁ d hd c' List.mem_cons_self⟩
  have hB : ∀ d ∈ Q', c' < d := (List.pairwise_cons.1 hQ₂).1
  refine ⟨_, Q.filter (wide w r), Q'.filter (wide w r), rfl, ?_, ?_,
    fun d hd => hP d (List.mem_filter.1 hd).1, fun d hd => ?_,
    fun d hd => hB d (List.mem_filter.1 hd).1⟩
  · conv_lhs => rw [hcut]
    simp [h.first, h.last]
  · have e : ∀ l : List (Fin w.length), (∀ d ∈ l, d ≠ c') →
        l.filter (wide w r') = l.filter (wide w r) :=
      fun l hl => List.filter_congr fun d hd => h.wide_eq (hl d hd)
    conv_lhs => rw [hcut]
    simp [h.first', h.last', e _ fun d hd => ((hP d hd).trans h.lt).ne,
      e Q fun d hd => (hM d hd).2.ne, e Q' fun d hd => (hB d hd).ne']
  · exact ⟨(hM d (List.mem_filter.1 hd).1).1, (hM d (List.mem_filter.1 hd).1).2,
      (List.mem_filter.1 hd).2⟩

variable (a : LevelColouring w N r) (s : Bool)

/-- The first level is kept. -/
theorem bigonEquiv_zero : (h.bigonEquiv (a, s)).1 0 = a.1 0 :=
  middleSwap_of_outside s _ (.inl (by simp))

/-- **The choices** are the same away from the two rows, `s` at the last, and at the first that of
the colouring with one thick edge is that of both together. -/
theorem choices_bigon :
    (∀ d, d ≠ c → d ≠ c' → decide ((h.bigonEquiv (a, s)).1 d.succ ≠
        (h.bigonEquiv (a, s)).1 d.castSucc) = decide (a.1 d.succ ≠ a.1 d.castSucc)) ∧
      decide ((h.bigonEquiv (a, s)).1 c'.succ ≠ (h.bigonEquiv (a, s)).1 c'.castSucc) = s ∧
      decide (a.1 c.succ ≠ a.1 c.castSucc) =
        xor (decide ((h.bigonEquiv (a, s)).1 c.succ ≠ (h.bigonEquiv (a, s)).1 c.castSucc)) s := by
  have hc : c.1 < c'.1 := h.lt
  show (∀ d, d ≠ c → d ≠ c' → decide (middleSwap w c c' s a.1 d.succ ≠
      middleSwap w c c' s a.1 d.castSucc) = _) ∧ _ = s ∧ _ = xor (decide (
        middleSwap w c c' s a.1 c.succ ≠ middleSwap w c c' s a.1 c.castSucc)) s
  refine ⟨fun d h₁ h₂ => ?_, congrArg Prod.snd (h.bigonEquiv.left_inv (a, s)), ?_⟩
  · rw [ne_eq, Fin.ext_iff] at h₁ h₂
    by_cases hd : c.1 < d.1 ∧ d.1 < c'.1
    · unfold middleSwap
      simp only [Fin.val_succ, Fin.val_castSucc, show c.1 < d.1 + 1 by omega, hd.1,
        show d.1 + 1 ≤ c'.1 by omega, hd.2.le, and_true]
      split_ifs
      · rw [decide_eq_decide, not_iff_not]
        exact (Equiv.surjective _).injective_comp_right.eq_iff
      · rfl
    · rw [middleSwap_of_outside s _ (l := d.succ) (by simp only [Fin.val_succ]; omega),
        middleSwap_of_outside s _ (l := d.castSucc) (by simp only [Fin.val_castSucc]; omega)]
  · rw [middleSwap_of_outside s _ (l := c.castSucc) (.inl le_rfl)]
    have hne := h.ne_colours (.inl rfl) a
    have key : middleSwap w c c' s a.1 c.succ =
        if s = true then a.1 c.succ ∘ Equiv.swap (lo w c) (hi w c) else a.1 c.succ := by
      unfold middleSwap
      exact if_congr ⟨And.left, fun hs => ⟨hs, by simp, Nat.succ_le_of_lt hc⟩⟩ rfl rfl
    rw [key]
    have hd := a.2.2 c
    rw [if_pos h.first] at hd
    have hflip : a.1 c.succ ∘ Equiv.swap (lo w c) (hi w c) ≠ a.1 c.succ := fun e =>
      hne (by simpa using congrFun e (hi w c))
    cases s
    · simp
    · rcases hd.2 with e | e
      · simp [e ▸ hflip, e]
      · have e' : a.1 c.succ ∘ Equiv.swap (lo w c) (hi w c) = a.1 c.castSucc := by
          rw [e]; funext p; simp
        simp [e', (e' ▸ hflip).symm]

/-- The choices at a list of letters off the two rows are the same. -/
theorem map_choices_bigon {l : List (Fin w.length)} (hl : ∀ d ∈ l, d ≠ c ∧ d ≠ c') :
    (l.map fun d => decide ((h.bigonEquiv (a, s)).1 d.succ ≠
        (h.bigonEquiv (a, s)).1 d.castSucc)) =
      l.map fun d => decide (a.1 d.succ ≠ a.1 d.castSucc) :=
  List.map_congr_left fun d hd => (h.choices_bigon a s).1 d (hl d hd).1 (hl d hd).2

/-- **The circles of each colour are kept.** -/
theorem mono_levelData (i : Fin N) :
    (levelData (h.bigonEquiv (a, s))).mono i = (levelData a).mono i := by
  obtain ⟨A, M, B, -, hr, hr', hA, hM, hB⟩ := h.exists_rows
  obtain ⟨-, hlast, hfirst⟩ := h.choices_bigon a s
  have hperm : strandPerm (k := m) (wideWord w r')
      (choicesOf (wide w r') (h.bigonEquiv (a, s)).1) =
        strandPerm (wideWord w r) (choicesOf (wide w r) a.1) := by
    refine Equiv.ext fun p => congrFun (?_ : bottomLevel _ id _ = bottomLevel _ id _) p
    simp only [wideWord, presentLetters, choicesOf, hr, hr', List.map_append, List.map_cons]
    rw [h.map_choices_bigon a s fun d hd => ⟨(hA d hd).ne, ((hA d hd).trans h.lt).ne⟩,
      h.map_choices_bigon a s fun d hd => ⟨(hM d hd).1.ne', (hM d hd).2.1.ne⟩,
      h.map_choices_bigon a s fun d hd => ⟨(h.lt.trans (hB d hd)).ne', (hB d hd).ne'⟩,
      hlast, hfirst, h.letter_eq, bottomLevel_append _ _ _ _ _ (by simp),
      bottomLevel_append _ _ _ _ _ (by simp)]
    simp only [bottomLevel, List.headD_cons, List.tail_cons]
    rw [bottomLevel_append _ _ _ _ _ (by simp), bottomLevel_append _ _ _ _ _ (by simp)]
    simp only [bottomLevel, List.headD_cons, List.tail_cons]
    rw [← bottomLevel_crossLevel s _ fun z hz => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hz
      exact h.letter_far (hM d hd).1 (hM d hd).2.1 (hM d hd).2.2]
    congr 2
    generalize decide ((h.bigonEquiv (a, s)).1 c.succ ≠ (h.bigonEquiv (a, s)).1 c.castSucc) = x
    cases x <;> cases s
    case true.true => exact (crossLevel_crossLevel _ true _).trans (by simp [crossLevel])
    all_goals simp [crossLevel]
  simp only [levelData, strandCircles, h.bigonEquiv_zero]
  rw [hperm]
  congr!

/-- The thick edges with two given colours gain the one at the last row. -/
theorem pairLetters_bigon (i j : Fin N) :
    pairLetters i j (wideWord w r') ((h.bigonEquiv (a, s)).1 0)
        (choicesOf (wide w r') (h.bigonEquiv (a, s)).1) =
      pairLetters i j (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1) +
        if IsPositiveAt i j (w.get c).1.1 (a.1 c.succ) ∨
          IsPositiveAt j i (w.get c).1.1 (a.1 c.succ) then 1 else 0 := by
  have hsum : ∀ (t : (diagram w).State) (x : LevelColouring w N t),
      pairLetters i j (wideWord w t) (x.1 0) (choicesOf (wide w t) x.1) =
        ∑ d, if wide w t d = true ∧ (IsPositiveAt i j (w.get d).1.1 (x.1 d.castSucc) ∨
          IsPositiveAt j i (w.get d).1.1 (x.1 d.castSucc)) then 1 else 0 := fun t x => by
    rw [← Finset.card_filter]
    exact pairLetters_choicesOf i j (fun d => (w.get d).1.1) (wide w t) (letter_lt w) x.1
      fun d => (isStep_iff w N t d _ _).2 (x.2.2 d)
  rw [hsum, hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c'),
    ← Finset.add_sum_erase (a := c') _ _ (Finset.mem_univ c')]
  have hc : c.1 < c'.1 := h.lt
  have hother : ∀ d ∈ Finset.univ.erase c', (wide w r' d = true ∧
      (IsPositiveAt i j (w.get d).1.1 ((h.bigonEquiv (a, s)).1 d.castSucc) ∨
        IsPositiveAt j i (w.get d).1.1 ((h.bigonEquiv (a, s)).1 d.castSucc))) ↔
      (wide w r d = true ∧ (IsPositiveAt i j (w.get d).1.1 (a.1 d.castSucc) ∨
        IsPositiveAt j i (w.get d).1.1 (a.1 d.castSucc))) := by
    intro d hd
    rw [h.wide_eq (Finset.ne_of_mem_erase hd)]
    refine and_congr_right fun hw => ?_
    show (IsPositiveAt i j _ (middleSwap w c c' s a.1 _) ∨
      IsPositiveAt j i _ (middleSwap w c c' s a.1 _)) ↔ _
    by_cases hd' : c.1 < d.1 ∧ d.1 < c'.1
    · obtain ⟨hl, hh⟩ := h.far d hd'.1 hd'.2 hw
      simp only [isPositiveAt_iff, middleSwap_apply_of_ne s a.1 _ hl.1.symm hh.1.symm,
        middleSwap_apply_of_ne s a.1 _ hl.2.symm hh.2.symm]
    · rw [middleSwap_of_outside s _ (l := d.castSucc) (by
        have := Fin.val_ne_iff.2 (Finset.ne_of_mem_erase hd)
        simp only [Fin.val_castSucc]; omega)]
  rw [Finset.sum_congr rfl fun d hd => if_congr (hother d hd) rfl rfl, if_neg (c := wide w r c' =
    true ∧ _) (by simp [h.last]), zero_add, add_comm]
  congr 1
  refine if_congr ?_ rfl rfl
  obtain ⟨blo, bhi⟩ := middleSwap_first h.lt s a.1
  have bm : ∀ {q}, q = lo w c ∨ q = hi w c → (h.bigonEquiv (a, s)).1 c'.castSucc q =
      middleSwap w c c' s a.1 c.succ q :=
    fun hq => h.level_eq (.inr rfl) _ hq hc le_rfl
  simp only [h.last', true_and, isPositiveAt_iff, h.lo_eq, h.hi_eq, bm (.inl rfl), bm (.inr rfl),
    blo, bhi]
  cases s
  · exact Iff.rfl
  · simp only [cond_true]
    tauto

/-- **The circles of two colours lose those of the bigon.** -/
theorem bi_levelData (i j : Fin N) :
    (levelData (h.bigonEquiv (a, s))).bi i j = (levelData a).bi i j -
      if IsPositiveAt i j (w.get c).1.1 (a.1 c.succ) ∨
        IsPositiveAt j i (w.get c).1.1 (a.1 c.succ) then 1 else 0 := by
  have hmono := fun i => h.mono_levelData a s i
  simp only [levelData] at hmono ⊢
  rw [hmono, hmono, h.pairLetters_bigon a s i j]
  push_cast
  ring

end IsBigon

end BraidDrawing

end GlFoam
