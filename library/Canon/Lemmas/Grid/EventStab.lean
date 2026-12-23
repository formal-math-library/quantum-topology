/-
Markov stabilisation of the braid word by grid moves.
-/
import Canon.Lemmas.Grid.EventWordEq
import Canon.Lemmas.Grid.EventConj
import Canon.Lemmas.Grid.EventLabel

/-!
# Markov stabilisation

In a valid coloured list of real events with at least one strand, a jump without crossing of the
highest strand is inserted before the first event and then split, the second half first, at a
height of the colour of that strand above all heights of the list.  The new row carries a new
strand all around, which is the highest one throughout and makes one crossing with the strand
below it.  Hence a list with `s` strands and the word `w` is joined by labelled grid moves to a
list with `s + 1` strands and the word `w` followed by a crossing at the position `s - 1`, of
either sign, the new strand having the colour of the highest old one.
-/

namespace Grid

namespace Events

/-- A finite list of real numbers has a strict upper bound. -/
private theorem exists_forall_lt (l : List ℝ) : ∃ h : ℝ, ∀ y ∈ l, y < h := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨h, hh⟩ := ih
    refine ⟨max a h + 1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    · exact lt_trans (hh y hy) (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))

/-- A row above all the rows that carry a strand and above all the heights of a list of events
may be added to the rows that carry a strand: the list can still be read, and its jumps are the
same. -/
private theorem runs_insert_top {A : Finset ℝ} {L : List (ℝ × ℝ)} {h : ℝ}
    (hA : ∀ y ∈ A, y < h) (hL : ∀ e ∈ L, e.1 < h ∧ e.2 < h) (hr : Runs A L) :
    Runs (insert h A) L ∧ jw (insert h A) L = jw A L := by
  induction L generalizing A with
  | nil => exact ⟨trivial, rfl⟩
  | cons e L ih =>
    obtain ⟨h1, h2, h3⟩ := hr
    have he := hL e List.mem_cons_self
    have hstep : step (insert h A) e = insert h (step A e) := by
      unfold step
      rw [Finset.erase_insert_of_ne (ne_of_gt he.1), Finset.insert_comm]
    have hsym : sym (insert h A) e = sym A e := by
      unfold sym
      rw [Finset.erase_insert_of_ne (ne_of_gt he.1), Finset.filter_insert, Finset.filter_insert,
        if_neg (not_lt_of_gt he.1), if_neg (not_lt_of_gt he.2)]
    have hA' : ∀ y ∈ step A e, y < h := by
      intro y hy
      unfold step at hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact he.2
      · exact hA y (Finset.mem_of_mem_erase hy)
    obtain ⟨ih1, ih2⟩ := ih hA' (fun f hf => hL f (List.mem_cons_of_mem _ hf)) h3
    refine ⟨⟨Finset.mem_insert_of_mem h1, ?_, ?_⟩, ?_⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨ne_of_lt he.2, h2⟩
    · rw [hstep]
      exact ih1
    · simp only [jw]
      rw [hsym, hstep, ih2]

variable {l : ℕ} {χ : ℝ → Fin l}

/-- Let the first event of a valid list with `s` strands be a jump without crossing of the
highest strand, upwards or downwards as `!b` says.  If this event is split, the second half
first, at a height `h` of its colour above all heights of the list, then the new list has
`s + 1` strands, whose colours are those of the old strands followed by the colour of the
highest old one once more, and its braid word is the old one preceded by one crossing at the
position `s - 1` with the sign `b`. -/
private theorem strands_word_split_top {x o h : ℝ} {L : List (ℝ × ℝ)} {s : ℕ} {b : Bool}
    {J : List (ℕ × ℕ × Bool)} (hv : Valid ((x, o) :: L))
    (hv' : Valid ((h, o) :: (x, h) :: L)) (hs : strands ((x, o) :: L) = s) (hs1 : 1 ≤ s)
    (hj : jw (init ((x, o) :: L)) ((x, o) :: L) = (s - 1, s - 1, !b) :: J)
    (hh : ∀ y ∈ ((x, o) :: L).map Prod.fst, y < h) (hχ : χ h = χ x) :
    strands ((h, o) :: (x, h) :: L) = s + 1 ∧
      labels χ (init ((h, o) :: (x, h) :: L)) = labels χ (init ((x, o) :: L)) ++
        (labels χ (init ((x, o) :: L))).drop (s - 1) ∧
      word ((h, o) :: (x, h) :: L) = (s - 1, b) :: wordOf J := by
  set A₀ := init ((x, o) :: L) with hA₀
  obtain ⟨hxA, hoA, hrL⟩ : Runs A₀ ((x, o) :: L) := hv.runs_init
  have hcard : A₀.card = s := hs
  have hxo : x ≠ o := hv.2.2.2 (x, o) List.mem_cons_self
  -- the heights of the list lie below `h`
  have hA₀h : ∀ y ∈ A₀, y < h := by
    intro y hy
    refine hh y ?_
    have := (Finset.mem_filter.1 hy).1
    simpa using this
  have hxh : x < h := hh x (by simp)
  have hoh : o < h := by
    refine hh o ((hv.2.2.1 o).2 ?_)
    simp
  have hLh : ∀ e ∈ L, e.1 < h ∧ e.2 < h := by
    intro e he
    refine ⟨hh e.1 ?_, hh e.2 ((hv.2.2.1 e.2).2 ?_)⟩
    · exact List.mem_map.2 ⟨e, List.mem_cons_of_mem _ he, rfl⟩
    · exact List.mem_map.2 ⟨e, List.mem_cons_of_mem _ he, rfl⟩
  have hhA₀ : h ∉ A₀ := fun hm => lt_irrefl h (hA₀h h hm)
  -- the first jump of the list
  have hsym : sym A₀ (x, o) = (s - 1, s - 1, !b) ∧ jw (step A₀ (x, o)) L = J := by
    have := hj
    simp only [jw] at this
    exact ⟨(List.cons.inj this).1, (List.cons.inj this).2⟩
  obtain ⟨hsym, hjL⟩ := hsym
  have h1 : (A₀.filter (· < x)).card = s - 1 := congrArg Prod.fst hsym
  have h2 : ((A₀.erase x).filter (· < o)).card = s - 1 := congrArg (fun t => t.2.1) hsym
  have h3 : decide (x < o) = !b := congrArg (fun t => t.2.2) hsym
  have hcard' : (A₀.erase x).card = s - 1 := by rw [Finset.card_erase_of_mem hxA, hcard]
  have hxtop : ∀ y ∈ A₀.erase x, y < x := by
    have hf : (A₀.erase x).filter (· < x) = A₀.filter (· < x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun hy => ⟨hy.1.2, hy.2⟩, fun hy => ⟨⟨ne_of_lt hy.2, hy.1⟩, hy.2⟩⟩
    have : ((A₀.erase x).filter (· < x)).card = (A₀.erase x).card := by rw [hf, h1, hcard']
    exact Finset.card_filter_eq_iff.1 this
  have hotop : ∀ y ∈ A₀.erase x, y < o :=
    Finset.card_filter_eq_iff.1 (by rw [h2, hcard'])
  -- the list after the split can be read from the old rows and the new one
  have hstep1 : step (insert h A₀) (h, o) = insert o A₀ := by
    unfold step
    rw [Finset.erase_insert hhA₀]
  have hstep2 : step (insert o A₀) (x, h) = insert h (step A₀ (x, o)) := by
    unfold step
    rw [Finset.erase_insert_of_ne (Ne.symm hxo)]
  have hB : ∀ y ∈ step A₀ (x, o), y < h := by
    intro y hy
    unfold step at hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hoh
    · exact hA₀h y (Finset.mem_of_mem_erase hy)
  obtain ⟨hrL', hjL'⟩ := runs_insert_top hB hLh hrL
  have hr' : Runs (insert h A₀) ((h, o) :: (x, h) :: L) := by
    refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨ne_of_lt hoh, hoA⟩
    · rw [hstep1]
      refine ⟨Finset.mem_insert_of_mem hxA, ?_, ?_⟩
      · rw [Finset.mem_insert, not_or]
        exact ⟨ne_of_gt hoh, hhA₀⟩
      · rw [hstep2]
        exact hrL'
  have hinit : init ((h, o) :: (x, h) :: L) = insert h A₀ := by
    refine hv'.init_eq_of_runs hr' fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · simp
    · have := (Finset.mem_filter.1 hy).1
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
      simp only [List.map_cons, List.mem_cons]
      tauto
  refine ⟨?_, ?_, ?_⟩
  · unfold strands
    rw [hinit, Finset.card_insert_of_notMem hhA₀, hcard]
  · -- the colours: the new row is the highest, and has the colour of the highest old strand
    have hget : (labels χ A₀)[s - 1]? = some (χ x) := by
      have h0 := getElem?_labels (χ := χ) hxA
      rwa [show rank A₀ x = s - 1 from h1] at h0
    have hlen : (labels χ A₀).length = s := by rw [length_labels, hcard]
    have hlt : s - 1 < (labels χ A₀).length := by omega
    have hdrop : (labels χ A₀).drop (s - 1) = [χ x] := by
      rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega)]
      rw [List.getElem?_eq_getElem hlt] at hget
      rw [Option.some.inj hget]
    rw [hinit, labels_insert_of_forall_lt hA₀h, hdrop, hχ]
  -- the two new jumps
  have hf1 : (insert h A₀).filter (· < h) = A₀ := by
    rw [Finset.filter_insert, if_neg (lt_irrefl h)]
    exact Finset.filter_true_of_mem hA₀h
  have hf2 : ((insert o A₀).erase x).filter (· < h) = insert o (A₀.erase x) := by
    rw [Finset.erase_insert_of_ne (Ne.symm hxo)]
    refine Finset.filter_true_of_mem fun y hy => ?_
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hoh
    · exact hA₀h y (Finset.mem_of_mem_erase hy)
  have hc2 : (insert o (A₀.erase x)).card = s := by
    rw [Finset.card_insert_of_notMem fun hm => hoA (Finset.mem_of_mem_erase hm), hcard']
    omega
  have hjw : jw (insert h A₀) ((h, o) :: (x, h) :: L) =
      (s, (A₀.filter (· < o)).card, decide (h < o)) ::
        (((insert o A₀).filter (· < x)).card, s, decide (x < h)) :: J := by
    simp only [jw]
    rw [hstep1, hstep2, hjL', hjL]
    unfold sym
    rw [hf1, hf2, hc2, hcard, Finset.erase_insert hhA₀]
  unfold word
  rw [hinit, hjw]
  simp only [wordOf, List.flatMap_cons]
  cases b with
  | false =>
    -- the jump without crossing goes upwards: `o` is above all the rows that carry a strand
    have hxo' : x < o := by simpa using h3
    have hfo : A₀.filter (· < o) = A₀ := by
      refine Finset.filter_true_of_mem fun y hy => ?_
      by_cases hyx : y = x
      · rw [hyx]; exact hxo'
      · exact hotop y (Finset.mem_erase.2 ⟨hyx, hy⟩)
    have hfx : (insert o A₀).filter (· < x) = A₀.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_gt hxo')]
    rw [hfo, hfx, h1, hcard]
    have e1 : letters s s = [] := by simp [letters]
    have e2 : letters (s - 1) s = [(s - 1, false)] := by
      have : s - (s - 1) = 1 := by omega
      simp [letters, this]
    rw [e1, e2]
    rfl
  | true =>
    -- the jump without crossing goes downwards: `o` is between `x` and the other rows
    have hox : o < x := by
      have : ¬ x < o := by simpa using h3
      exact lt_of_le_of_ne (not_lt.1 this) (Ne.symm hxo)
    have hfo : A₀.filter (· < o) = A₀.erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun hy => ⟨fun hyx => ?_, hy.1⟩,
        fun hy => ⟨hy.2, hotop y (Finset.mem_erase.2 hy)⟩⟩
      rw [hyx] at hy
      exact lt_asymm hy.2 hox
    have hfx : ((insert o A₀).filter (· < x)).card = s := by
      rw [Finset.filter_insert, if_pos hox, Finset.card_insert_of_notMem, h1]
      · omega
      · exact fun hm => hoA (Finset.mem_of_mem_filter _ hm)
    rw [hfo, hfx, hcard']
    have e1 : letters s s = [] := by simp [letters]
    have e2 : letters s (s - 1) = [(s - 1, true)] := by
      have h' : ¬ s ≤ s - 1 := by omega
      have : s - (s - 1) = 1 := by omega
      simp [letters, h', this]
    rw [e1, e2]
    rfl

/-- A coloured list of events with `s ≥ 1` strands whose braid word `w` is a word on `s` strands
is joined by labelled grid moves to any coloured list with `s + 1` strands whose braid word is `w`
followed by one crossing at the position `s - 1`, of either sign, if the colours of its strands
are those of the first list followed by the colour of the highest strand once more. -/
theorem joined_stab (hc : DenseColours χ) {s : ℕ} {w : List (ℕ × Bool)} (b : Bool)
    (hs : 1 ≤ s) (hw : ∀ l ∈ w, l.1 + 1 < s) (L : List (Fin l)) :
    Joined χ (s, w) L (s + 1, w ++ [(s - 1, b)]) (L ++ L.drop (s - 1)) := by
  refine Joined.of_forall fun hL hinv => ?_
  obtain ⟨E₀, hv₀, hs₀, hcol₀, hl₀, hj₀⟩ := exists_valid_jw hc s w hw L hL hinv
  have hw₀ : word E₀ = w := by
    unfold word
    rw [hj₀, wordOf_map_unitJump_append_closing]
  -- a jump without crossing of the highest strand before the first event
  obtain ⟨E₁, hv₁, hm₁, hs₁, hcol₁, hl₁, hj₁⟩ := exists_insert_hop hc hv₀ hcol₀ (J₁ := [])
    (J₂ := w.map unitJump ++ closing s) (by simpa using hj₀) (p := s - 1)
    (by rw [hs₀]; omega) (!b)
  rw [List.nil_append] at hj₁
  obtain ⟨⟨x, o⟩, L₁, rfl⟩ : ∃ e L₁, E₁ = e :: L₁ := by
    cases E₁ with
    | nil => simp [jw] at hj₁
    | cons e L₁ => exact ⟨e, L₁, rfl⟩
  -- split it at a height of its colour above all heights, the second half first
  obtain ⟨h₀, hh₀⟩ := exists_forall_lt (((x, o) :: L₁).map Prod.fst)
  obtain ⟨h, hh₀h, -, hχh⟩ := hc (χ x) h₀ (h₀ + 1) (lt_add_one h₀)
  have hh : ∀ y ∈ ((x, o) :: L₁).map Prod.fst, y < h := fun y hy => (hh₀ y hy).trans hh₀h
  have hnot : h ∉ ([] ++ (x, o) :: L₁).map Prod.fst := fun hm => lt_irrefl h (hh h hm)
  have hv₂ : Valid ((h, o) :: (x, h) :: L₁) := Valid.split_bwd (L₁ := []) hv₁ hnot
  have hm₂ : MoveEquiv χ ((x, o) :: L₁) ((h, o) :: (x, h) :: L₁) :=
    moveEquiv_split_bwd (L₁ := []) hv₁ hcol₁ hnot hχh
  have hcol₂ : Coloured χ ((h, o) :: (x, h) :: L₁) := by
    simp only [coloured_cons] at hcol₁ ⊢
    exact ⟨hχh.trans hcol₁.1, hχh.symm, hcol₁.2⟩
  obtain ⟨hs₂, hl₂, hw₂⟩ := strands_word_split_top hv₁ hv₂ (hs₁.trans hs₀) hs hj₁ hh hχh
  rw [wordOf_map_unitJump_append_closing] at hw₂
  rw [hl₁, hl₀] at hl₂
  -- the new crossing is moved to the end of the word
  have hJ : Joined χ (s, w) L (s + 1, (s - 1, b) :: w) (L ++ L.drop (s - 1)) :=
    joined_of_exists hc hv₀ hv₂ hcol₀ hcol₂ hs₀ hw₀ hl₀ hs₂ hw₂ hl₂ (hm₁.trans hv₁ hm₂)
  have hw' : ∀ l ∈ w, l.1 + 1 < s + 1 := fun l hl => Nat.lt_succ_of_lt (hw l hl)
  have hrot := joined_rotate hc (l₀ := (s - 1, b)) (by simp; omega) hw' (L ++ L.drop (s - 1))
  -- the crossing exchanges two strands of one colour
  have hstep : labelStep (L ++ L.drop (s - 1)) (unitJump (s - 1, b)) = L ++ L.drop (s - 1) :=
    labelStep_unitJump_append_drop b hs hL
  rw [hstep] at hrot
  exact Joined.trans_of_valid hv₂ hcol₂ hs₂ hw₂ hl₂ hJ hrot

end Events

end Grid
