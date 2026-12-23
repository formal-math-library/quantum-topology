/-
The rows that carry a strand along a valid list of events.
-/
import Canon.Lemmas.Grid.EventList

/-!
# The strands along a valid list of events

For a valid list of events, the rows that carry a strand on the left of the first event are
the only set of heights of the list from which the list can be read; reading the whole list
gives this set back.  A row carries a strand exactly between the event that reaches it and the
event that leaves it, in the cyclic order of the events.  Rotating the list rotates its list of
jumps.
-/

namespace Grid

namespace Events

variable {H : Type*} [LinearOrder H]

/-- A row carries a strand after an event if it is the row reached, or if it carried a strand
before and is not the row left. -/
private theorem mem_step {A : Finset H} {e : H × H} {y : H} :
    y ∈ step A e ↔ y = e.2 ∨ (y ≠ e.1 ∧ y ∈ A) := by
  simp [step]

/-- Reading two lists one after the other. -/
theorem runs_append {A : Finset H} {E E' : List (H × H)} :
    Runs A (E ++ E') ↔ Runs A E ∧ Runs (after A E) E' := by
  induction E generalizing A with
  | nil => simp [Runs, after_nil]
  | cons e E ih => simp [Runs, after_cons, ih, and_assoc]

/-- An event that leaves a row with a strand and reaches a row without one does not change the
number of rows that carry a strand. -/
private theorem card_step {A : Finset H} {e : H × H} (h1 : e.1 ∈ A) (h2 : e.2 ∉ A) :
    (step A e).card = A.card := by
  have h3 : e.2 ∉ A.erase e.1 := fun h => h2 (Finset.mem_of_mem_erase h)
  have h4 : 0 < A.card := Finset.card_pos.2 ⟨_, h1⟩
  rw [step, Finset.card_insert_of_notMem h3, Finset.card_erase_of_mem h1]
  omega

/-- Reading a list of events does not change the number of rows that carry a strand. -/
theorem Runs.card_after {A : Finset H} {E : List (H × H)} (h : Runs A E) :
    (after A E).card = A.card := by
  induction E generalizing A with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [after_cons, ih h3, card_step h1 h2]

/-- The rows that carry a strand after one more event of a list. -/
private theorem after_take_succ (A : Finset H) {E : List (H × H)} {t : ℕ} (ht : t < E.length) :
    after A (E.take (t + 1)) = step (after A (E.take t)) E[t] := by
  rw [← List.take_append_getElem ht, after_append]
  rfl

/-- A list can be read from a set of rows if each of its events can be read from the rows that
carry a strand after the events before it. -/
private theorem runs_of_forall {A : Finset H} {E : List (H × H)}
    (h : ∀ (t : ℕ) (ht : t < E.length),
      E[t].1 ∈ after A (E.take t) ∧ E[t].2 ∉ after A (E.take t)) : Runs A E := by
  have key : ∀ t, t ≤ E.length → Runs A (E.take t) := by
    intro t
    induction t with
    | zero => exact fun _ => trivial
    | succ t ih =>
      intro ht
      rw [← List.take_append_getElem ht, runs_append]
      exact ⟨ih (Nat.le_of_succ_le ht), (h t ht).1, (h t ht).2, trivial⟩
  simpa using key E.length le_rfl

/-- In a list that can be read from a set of rows, each event leaves a row that carries a
strand after the events before it, and reaches a row that carries none. -/
private theorem Runs.forall_getElem {A : Finset H} {E : List (H × H)} (h : Runs A E) (t : ℕ)
    (ht : t < E.length) : E[t].1 ∈ after A (E.take t) ∧ E[t].2 ∉ after A (E.take t) := by
  rw [← List.take_append_drop t E, List.drop_eq_getElem_cons ht, runs_append] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-- In a list without repetition, the place of an entry is the only place where it stands. -/
private theorem idxOf_eq_iff_of_nodup {l : List H} (hl : l.Nodup) {t : ℕ} (ht : t < l.length)
    (y : H) : l.idxOf y = t ↔ y = l[t] := by
  constructor
  · intro h
    subst h
    exact (List.getElem_idxOf ht).symm
  · rintro rfl
    exact hl.idxOf_getElem t ht

/-- In a valid list, the event that reaches a row is not the event that leaves it. -/
private theorem Valid.idxOf_ne {E : List (H × H)} (hv : Valid E) {y : H}
    (hy : y ∈ E.map Prod.fst) : (E.map Prod.snd).idxOf y ≠ (E.map Prod.fst).idxOf y := by
  intro h
  have hd : (E.map Prod.fst).idxOf y < (E.map Prod.fst).length := List.idxOf_lt_length_iff.2 hy
  have ha : (E.map Prod.snd).idxOf y < (E.map Prod.snd).length :=
    List.idxOf_lt_length_iff.2 ((hv.2.2.1 y).1 hy)
  have hd' : (E.map Prod.fst).idxOf y < E.length := by simpa using hd
  have e1 : E[(E.map Prod.fst).idxOf y].1 = y := by
    rw [← List.getElem_map Prod.fst (h := hd)]
    exact List.getElem_idxOf hd
  have e2 : E[(E.map Prod.fst).idxOf y].2 = y := by
    have e3 := List.getElem_idxOf ha
    rw [List.getElem_map] at e3
    simpa only [h] using e3
  exact hv.2.2.2 _ (List.getElem_mem hd') (e1.trans e2.symm)

/-- A row carries a strand after the first `t` events of a valid list exactly if `t` lies
between the place of the event that reaches it and the place of the event that leaves it, in
the cyclic order. -/
theorem Valid.mem_after_take_iff {E : List (H × H)} (hv : Valid E) {t : ℕ} (ht : t ≤ E.length)
    (y : H) :
    y ∈ after (init E) (E.take t) ↔ y ∈ E.map Prod.fst ∧
      (((E.map Prod.snd).idxOf y < t ∧ t ≤ (E.map Prod.fst).idxOf y) ∨
        ((E.map Prod.fst).idxOf y < (E.map Prod.snd).idxOf y ∧
          ((E.map Prod.snd).idxOf y < t ∨ t ≤ (E.map Prod.fst).idxOf y))) := by
  induction t with
  | zero => simp [after_nil, init]
  | succ t ih =>
    have ht' : t < E.length := ht
    have h1 : y = E[t].2 ↔ (E.map Prod.snd).idxOf y = t := by
      rw [idxOf_eq_iff_of_nodup hv.2.1 (by simpa using ht'), List.getElem_map]
    have h2 : y = E[t].1 ↔ (E.map Prod.fst).idxOf y = t := by
      rw [idxOf_eq_iff_of_nodup hv.1 (by simpa using ht'), List.getElem_map]
    have h4 : (E.map Prod.snd).idxOf y = t → y ∈ E.map Prod.fst := fun h =>
      (hv.2.2.1 y).2 (List.idxOf_lt_length_iff.1 (by rw [h]; simpa using ht'))
    rw [after_take_succ _ ht', mem_step, ih ht'.le, h1, ne_eq, h2]
    by_cases hy : y ∈ E.map Prod.fst
    · have h3 := hv.idxOf_ne hy
      simp only [hy, true_and]
      omega
    · have h5 : (E.map Prod.snd).idxOf y ≠ t := fun h => hy (h4 h)
      simp [hy, h5]

/-- A valid list can be read from the rows that carry a strand on the left of its first
event. -/
theorem Valid.runs_init {E : List (H × H)} (hv : Valid E) : Runs (init E) E := by
  refine runs_of_forall fun t ht => ?_
  have hmem : E[t] ∈ E := List.getElem_mem ht
  have hy1 : E[t].1 ∈ E.map Prod.fst := List.mem_map_of_mem hmem
  have hy2 : E[t].2 ∈ E.map Prod.fst := (hv.2.2.1 _).2 (List.mem_map_of_mem hmem)
  have hd : (E.map Prod.fst).idxOf E[t].1 = t := by
    rw [idxOf_eq_iff_of_nodup hv.1 (by simpa using ht), List.getElem_map]
  have ha : (E.map Prod.snd).idxOf E[t].2 = t := by
    rw [idxOf_eq_iff_of_nodup hv.2.1 (by simpa using ht), List.getElem_map]
  have h1 := hv.idxOf_ne hy1
  have h2 := hv.idxOf_ne hy2
  rw [hv.mem_after_take_iff ht.le, hv.mem_after_take_iff ht.le]
  simp only [hy1, hy2, true_and, hd, ha] at h1 h2 ⊢
  omega

/-- After the last event of a valid list the rows that carry a strand are those that carried
one before the first event. -/
theorem Valid.after_init {E : List (H × H)} (hv : Valid E) : after (init E) E = init E := by
  ext y
  have h := hv.mem_after_take_iff le_rfl y
  rw [List.take_length] at h
  rw [h]
  have hinit : y ∈ init E ↔ y ∈ E.map Prod.fst ∧
      (E.map Prod.fst).idxOf y < (E.map Prod.snd).idxOf y := by
    simp [init]
  rw [hinit]
  by_cases hy : y ∈ E.map Prod.fst
  · have hd : (E.map Prod.fst).idxOf y < E.length := by
      simpa using List.idxOf_lt_length_iff.2 hy
    have ha : (E.map Prod.snd).idxOf y < E.length := by
      simpa using List.idxOf_lt_length_iff.2 ((hv.2.2.1 y).1 hy)
    simp only [hy, true_and]
    omega
  · simp [hy]

/-- Events that neither leave nor reach a row do not change whether it carries a strand. -/
private theorem mem_after_iff_of_forall_ne {A : Finset H} {L : List (H × H)} {y : H}
    (h : ∀ e ∈ L, y ≠ e.1 ∧ y ≠ e.2) : y ∈ after A L ↔ y ∈ A := by
  induction L generalizing A with
  | nil => rfl
  | cons e L ih =>
    have h1 := h e List.mem_cons_self
    rw [after_cons, ih fun e' he' => h e' (List.mem_cons_of_mem _ he'), mem_step]
    tauto

/-- A row is neither left nor reached by the events before the first event that touches it. -/
private theorem Valid.ne_of_mem_take {E : List (H × H)} (hv : Valid E) {y : H}
    (hy : y ∈ E.map Prod.fst) {m : ℕ} (h1 : m ≤ (E.map Prod.fst).idxOf y)
    (h2 : m ≤ (E.map Prod.snd).idxOf y) : ∀ e ∈ E.take m, y ≠ e.1 ∧ y ≠ e.2 := by
  intro e he
  constructor
  · rintro rfl
    have h3 : e.1 ∈ (E.map Prod.fst).take m := by
      rw [← List.map_take]
      exact List.mem_map_of_mem he
    have h4 := (List.mem_take_iff_idxOf_lt hy).1 h3
    omega
  · rintro rfl
    have h3 : e.2 ∈ (E.map Prod.snd).take m := by
      rw [← List.map_take]
      exact List.mem_map_of_mem he
    have h4 := (List.mem_take_iff_idxOf_lt ((hv.2.2.1 _).1 hy)).1 h3
    omega

/-- If a valid list can be read from a set of rows, a row of the list is in the set exactly if
it is left before it is reached. -/
private theorem Valid.mem_iff_of_runs {E : List (H × H)} (hv : Valid E) {A : Finset H}
    (hr : Runs A E) {y : H} (hy : y ∈ E.map Prod.fst) :
    y ∈ A ↔ (E.map Prod.fst).idxOf y < (E.map Prod.snd).idxOf y := by
  have hd : (E.map Prod.fst).idxOf y < (E.map Prod.fst).length := List.idxOf_lt_length_iff.2 hy
  have ha : (E.map Prod.snd).idxOf y < (E.map Prod.snd).length :=
    List.idxOf_lt_length_iff.2 ((hv.2.2.1 y).1 hy)
  have hd' : (E.map Prod.fst).idxOf y < E.length := by simpa using hd
  have ha' : (E.map Prod.snd).idxOf y < E.length := by simpa using ha
  have hne := hv.idxOf_ne hy
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- reached first: the row carries no strand before
    have h1 := (hr.forall_getElem _ ha').2
    have e1 : E[(E.map Prod.snd).idxOf y].2 = y := by
      rw [← List.getElem_map Prod.snd (h := ha)]
      exact List.getElem_idxOf ha
    rw [e1, mem_after_iff_of_forall_ne (hv.ne_of_mem_take hy hlt.le le_rfl)] at h1
    exact ⟨fun h => absurd h h1, fun h => absurd h (lt_asymm hlt)⟩
  · -- left first: the row carries a strand before
    have h1 := (hr.forall_getElem _ hd').1
    have e1 : E[(E.map Prod.fst).idxOf y].1 = y := by
      rw [← List.getElem_map Prod.fst (h := hd)]
      exact List.getElem_idxOf hd
    rw [e1, mem_after_iff_of_forall_ne (hv.ne_of_mem_take hy le_rfl hlt.le)] at h1
    exact ⟨fun _ => hlt, fun _ => h1⟩

/-- The rows that carry a strand on the left of the first event of a valid list are the only
set of heights of the list from which the list can be read. -/
theorem Valid.init_eq_of_runs {E : List (H × H)} (hv : Valid E) {A : Finset H}
    (hr : Runs A E) (hA : ∀ y ∈ A, y ∈ E.map Prod.fst) : init E = A := by
  ext y
  have hinit : y ∈ init E ↔ y ∈ E.map Prod.fst ∧
      (E.map Prod.fst).idxOf y < (E.map Prod.snd).idxOf y := by
    simp [init]
  rw [hinit]
  constructor
  · rintro ⟨hy, hlt⟩
    exact (hv.mem_iff_of_runs hr hy).2 hlt
  · intro hy
    exact ⟨hA y hy, (hv.mem_iff_of_runs hr (hA y hy)).1 hy⟩

/-- A row that carries a strand after a list of events carried one before or is reached by an
event of the list. -/
private theorem mem_or_of_mem_after {A : Finset H} {L : List (H × H)} {y : H}
    (h : y ∈ after A L) : y ∈ A ∨ y ∈ L.map Prod.snd := by
  induction L generalizing A with
  | nil => exact Or.inl h
  | cons e L ih =>
    rw [after_cons] at h
    rcases ih h with h' | h'
    · rcases mem_step.1 h' with rfl | ⟨-, h''⟩
      · exact Or.inr (by simp)
      · exact Or.inl h''
    · exact Or.inr (by simp [h'])

/-- A rotated valid list is valid. -/
private theorem valid_append_comm {L₁ L₂ : List (H × H)} (hv : Valid (L₁ ++ L₂)) :
    Valid (L₂ ++ L₁) := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨?_, ?_, fun y => ?_, fun e he => h4 e ?_⟩
  · rw [List.map_append] at h1 ⊢
    exact List.nodup_append_comm.1 h1
  · rw [List.map_append] at h2 ⊢
    exact List.nodup_append_comm.1 h2
  · have h5 := h3 y
    simp only [List.map_append, List.mem_append] at h5 ⊢
    tauto
  · simp only [List.mem_append] at he ⊢
    tauto

/-- The rows that carry a strand on the left of a rotated list. -/
theorem Valid.init_rotate {L₁ L₂ : List (H × H)} (hv : Valid (L₁ ++ L₂)) :
    init (L₂ ++ L₁) = after (init (L₁ ++ L₂)) L₁ := by
  have hr := runs_append.1 hv.runs_init
  refine (valid_append_comm hv).init_eq_of_runs (runs_append.2 ⟨hr.2, ?_⟩) ?_
  · rw [← after_append, hv.after_init]
    exact hr.1
  · intro y hy
    have hy' : y ∈ (L₁ ++ L₂).map Prod.fst := by
      rcases mem_or_of_mem_after hy with h | h
      · exact List.mem_toFinset.1 (Finset.mem_filter.1 h).1
      · exact (hv.2.2.1 y).2 (by simp [h])
    simp only [List.map_append, List.mem_append] at hy' ⊢
    tauto

/-- Rotating a valid list does not change its number of strands. -/
theorem Valid.strands_rotate {L₁ L₂ : List (H × H)} (hv : Valid (L₁ ++ L₂)) :
    strands (L₂ ++ L₁) = strands (L₁ ++ L₂) := by
  rw [strands, strands, hv.init_rotate]
  exact (runs_append.1 hv.runs_init).1.card_after

/-- Rotating a valid list rotates its list of jumps. -/
theorem Valid.jw_rotate {L₁ L₂ : List (H × H)} (hv : Valid (L₁ ++ L₂)) :
    jw (init (L₂ ++ L₁)) (L₂ ++ L₁) =
      jw (after (init (L₁ ++ L₂)) L₁) L₂ ++ jw (init (L₁ ++ L₂)) L₁ := by
  rw [jw_append, hv.init_rotate, ← after_append, hv.after_init]

/-- The ranks in the jumps of a list that can be read from a set of rows are smaller than the
number of rows of the set. -/
private theorem Runs.lt_card_of_mem_jw {A : Finset H} {E : List (H × H)} (h : Runs A E)
    {j : ℕ × ℕ × Bool} (hj : j ∈ jw A E) : j.1 < A.card ∧ j.2.1 < A.card := by
  induction E generalizing A with
  | nil => simp [jw] at hj
  | cons e E ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [jw, List.mem_cons] at hj
    rcases hj with rfl | hj
    · constructor
      · exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨e.1, h1, lt_irrefl _⟩)
      · exact lt_of_le_of_lt (Finset.card_filter_le _ _) (Finset.card_erase_lt_of_mem h1)
    · have h4 := ih h3 hj
      rwa [card_step h1 h2] at h4

/-- The ranks in the jumps of a valid list are smaller than its number of strands. -/
theorem Valid.lt_of_mem_jw {E : List (H × H)} (hv : Valid E) {j : ℕ × ℕ × Bool}
    (hj : j ∈ jw (init E) E) : j.1 < strands E ∧ j.2.1 < strands E :=
  hv.runs_init.lt_card_of_mem_jw hj

/-- The jump of an event to a higher rank goes upwards and its jump to a lower rank goes
downwards, whatever the rows that carry a strand. -/
private theorem sym_flag (A : Finset H) (e : H × H) :
    ((sym A e).1 < (sym A e).2.1 → (sym A e).2.2 = true) ∧
      ((sym A e).2.1 < (sym A e).1 → (sym A e).2.2 = false) := by
  constructor
  · intro h
    by_contra hlt
    have hle : e.2 ≤ e.1 := by simpa [sym] using hlt
    refine absurd h (not_lt.2 (Finset.card_le_card ?_))
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
    exact ⟨hx.1.2, lt_of_lt_of_le hx.2 hle⟩
  · intro h
    by_contra hlt
    have hlt' : e.1 < e.2 := by simpa [sym] using hlt
    refine absurd h (not_lt.2 (Finset.card_le_card ?_))
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
    exact ⟨⟨hx.2.ne, hx.1⟩, hx.2.trans hlt'⟩

/-- Every jump of a list of events is the jump of one event from some set of rows. -/
private theorem exists_sym_of_mem_jw {A : Finset H} {E : List (H × H)} {j : ℕ × ℕ × Bool}
    (hj : j ∈ jw A E) : ∃ (B : Finset H) (e : H × H), j = sym B e := by
  induction E generalizing A with
  | nil => simp [jw] at hj
  | cons e E ih =>
    rw [jw, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact ⟨A, e, rfl⟩
    · exact ih hj

/-- In the jumps of a valid list a jump to a higher rank goes upwards and a jump to a lower
rank goes downwards. -/
theorem Valid.flag_of_mem_jw {E : List (H × H)} (_ : Valid E) {j : ℕ × ℕ × Bool}
    (hj : j ∈ jw (init E) E) : (j.1 < j.2.1 → j.2.2 = true) ∧ (j.2.1 < j.1 → j.2.2 = false) := by
  obtain ⟨B, e, rfl⟩ := exists_sym_of_mem_jw hj
  exact sym_flag B e

/-- The positions of the crossings of a valid list are smaller than its number of strands
minus one. -/
theorem Valid.lt_of_mem_word {E : List (H × H)} (hv : Valid E) {l : ℕ × Bool}
    (hl : l ∈ word E) : l.1 + 1 < strands E := by
  simp only [word, wordOf, List.mem_flatMap] at hl
  obtain ⟨j, hj, hl⟩ := hl
  obtain ⟨h1, h2⟩ := hv.lt_of_mem_jw hj
  unfold letters at hl
  split_ifs at hl with hpq
  · simp only [List.mem_map, List.mem_range'_1] at hl
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hl
    simp only
    omega
  · simp only [List.mem_map, List.mem_reverse, List.mem_range'_1] at hl
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hl
    simp only
    omega

end Events

end Grid
