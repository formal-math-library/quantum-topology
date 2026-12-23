/-
The braid relation between neighbouring crossings of a braid word, by grid moves.
-/
import Canon.Lemmas.Grid.EventWordEq
import Canon.Lemmas.Grid.EventRank

/-!
# The braid relation

If three successive jumps of a valid list of real events make the crossings `i`, `i + 1`, `i`
with the sign `true`, the last two are jumps of one strand and may be merged into one jump over
two strands; the first event then lies between the heights of the merged one and may be
exchanged with it by a commutation of columns, which gives the crossings `i + 1`, `i`, `i + 1`.
Hence two lists whose braid words differ by a braid relation are joined by grid moves.
-/

namespace Grid

namespace Events

section Rank

variable {H : Type*} [LinearOrder H]

/-- **The two events of the braid move.**  If the strand of rank `i + 1` jumps below the strand
of rank `i` at the event `e` and the strand of rank `i + 2` jumps below both at the next event
`f`, then the heights of `e` lie strictly between those of `f`, and with `f` read before `e`
the jumps are from the rank `i + 2` to the rank `i` and from the rank `i + 2` to the rank
`i + 1`. -/
private theorem sym_swap {B : Finset H} {e f : H × H} {i : ℕ} {u : Bool}
    (he1 : e.1 ∈ B) (he2 : e.2 ∉ B) (hf1 : f.1 ∈ step B e) (hf2 : f.2 ∉ step B e)
    (hse : sym B e = (i + 1, i, false)) (hsf : sym (step B e) f = (i + 2, i, u)) :
    (f.2 < e.2 ∧ e.2 < e.1 ∧ e.1 < f.1) ∧ f.1 ∈ B ∧ f.2 ∉ B ∧
      sym B f = (i + 2, i, false) ∧ sym (step B f) e = (i + 2, i + 1, false) := by
  obtain ⟨b, b'⟩ := e
  obtain ⟨c, c'⟩ := f
  simp only [sym, step, Prod.mk.injEq, decide_eq_false_iff_not, not_lt] at *
  obtain ⟨h1, h2, h3⟩ := hse
  obtain ⟨h4, h5, -⟩ := hsf
  have hb0 : b ∉ B.erase b := Finset.notMem_erase b B
  have hb'0 : b' ∉ B.erase b := fun h => he2 (Finset.mem_of_mem_erase h)
  have hB : insert b (B.erase b) = B := Finset.insert_erase he1
  have hbb' : b' < b := lt_of_le_of_ne h3 fun h => he2 (h ▸ he1)
  -- the ranks of `b` and `b'` among the rows other than `b`
  have n1 : ((B.erase b).filter (· < b)).card = i + 1 := by
    have := card_filter_lt_insert hb0 b
    rw [hB, h1, if_neg (lt_irrefl b)] at this
    omega
  -- the row `c` is above `b`
  have hc : c ∈ B.erase b ∧ b < c := by
    have h4' := card_filter_lt_insert hb'0 c
    rw [h4] at h4'
    rcases Finset.mem_insert.mp hf1 with rfl | hc
    · rw [if_neg (lt_irrefl c), h2] at h4'
      omega
    · refine ⟨hc, ?_⟩
      by_contra hcb
      have hcb' : c < b := lt_of_le_of_ne (not_lt.mp hcb) fun h => hb0 (h ▸ hc)
      have := card_filter_lt_strict hc hcb'
      split_ifs at h4' <;> omega
  obtain ⟨hc0, hbc⟩ := hc
  have hb'c : b' < c := hbb'.trans hbc
  have n3 : ((B.erase b).filter (· < c)).card = i + 1 := by
    have h4' := card_filter_lt_insert hb'0 c
    rw [h4, if_pos hb'c] at h4'
    omega
  -- the row `c'` is below `b'`
  have hc'0 : c' ∉ B.erase b := fun h => hf2 (Finset.mem_insert_of_mem h)
  have hc'b' : c' ≠ b' := fun h => hf2 (h ▸ Finset.mem_insert_self _ _)
  have h5' := card_filter_lt_erase hf1 c'
  rw [h5, card_filter_lt_insert hb'0 c'] at h5'
  have hc' : c' < b' := by
    by_contra hcb
    have hcb' : b' < c' := lt_of_le_of_ne (not_lt.mp hcb) (Ne.symm hc'b')
    have hm := card_filter_lt_mono (B.erase b) hcb'.le
    rw [if_pos hcb'] at h5'
    by_cases hcc : c < c'
    · have := card_filter_lt_strict hc0 hcc
      rw [if_pos hcc] at h5'
      omega
    · rw [if_neg hcc] at h5'
      omega
  have hc'b : c' < b := hc'.trans hbb'
  have hc'c : c' < c := hc'b.trans hbc
  have n4 : ((B.erase b).filter (· < c')).card = i := by
    rw [if_neg (not_lt.mpr hc'c.le), if_neg (not_lt.mpr hc'.le)] at h5'
    omega
  have hcB : c ∈ B := Finset.mem_of_mem_erase hc0
  have hc'B : c' ∉ B := by
    rw [← hB, Finset.mem_insert]
    rintro (h | h)
    · exact hc'b.ne h
    · exact hc'0 h
  -- the ranks among the rows of `B`
  have m1 : (B.filter (· < c)).card = i + 2 := by
    have := card_filter_lt_insert hb0 c
    rw [hB, if_pos hbc, n3] at this
    exact this
  have m2 : (B.filter (· < c')).card = i := by
    have := card_filter_lt_insert hb0 c'
    rw [hB, if_neg (not_lt.mpr hc'b.le), n4] at this
    exact this
  have m3 : (B.filter (· < b')).card = i := by
    have := card_filter_lt_insert hb0 b'
    rw [hB, if_neg (not_lt.mpr hbb'.le), h2] at this
    exact this
  have k1 : ((B.erase c).filter (· < c')).card = i := by
    have := card_filter_lt_erase hcB c'
    rw [if_neg (not_lt.mpr hc'c.le), m2] at this
    exact this
  have k2 : ((B.erase c).filter (· < b)).card = i + 1 := by
    have := card_filter_lt_erase hcB b
    rw [if_neg (not_lt.mpr hbc.le), h1] at this
    exact this
  have k3 : ((B.erase c).filter (· < b')).card = i := by
    have := card_filter_lt_erase hcB b'
    rw [if_neg (not_lt.mpr hb'c.le), m3] at this
    exact this
  have hc'1 : c' ∉ B.erase c := fun h => hc'B (Finset.mem_of_mem_erase h)
  have hb1 : b ∈ insert c' (B.erase c) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbc.ne, he1⟩)
  refine ⟨⟨hc', hbb', hbc⟩, hcB, hc'B, ⟨m1, k1, hc'c.le⟩, ?_, ?_, h3⟩
  · rw [card_filter_lt_insert hc'1, if_pos hc'b, k2]
  · have := card_filter_lt_erase hb1 b'
    rw [if_neg (not_lt.mpr hbb'.le), card_filter_lt_insert hc'1, if_pos hc', k3] at this
    exact this

/-- Two successive events with four different heights change the set of the rows that carry a
strand in the same way in both orders. -/
private theorem step_step_comm (B : Finset H) {e f : H × H} (h1 : e.1 ≠ f.2) (h2 : f.1 ≠ e.2) :
    step (step B f) e = step (step B e) f := by
  ext y
  simp only [step, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨h, rfl | ⟨h', hy⟩⟩)
    · exact Or.inr ⟨Ne.symm h2, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h', Or.inr ⟨h, hy⟩⟩
  · rintro (rfl | ⟨h, rfl | ⟨h', hy⟩⟩)
    · exact Or.inr ⟨Ne.symm h1, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h', Or.inr ⟨h, hy⟩⟩

end Rank

/-- The crossings of a jump from the rank `i + 2` to the rank `i`. -/
private theorem letters_add_two (i : ℕ) : letters (i + 2) i = [(i + 1, true), (i, true)] := by
  rw [letters, if_neg (by omega), show i + 2 - i = 2 by omega]
  rfl

variable {l : ℕ} {χ : ℝ → Fin l}

/-- Three successive jumps that make the crossings `i`, `i + 1`, `i` may be replaced by jumps
that make the crossings `i + 1`, `i`, `i + 1`; the colours of the strands do not change. -/
theorem exists_braid_move {E : List (ℝ × ℝ)} (hv : Valid E) (hcol : Coloured χ E)
    {J₁ J₂ : List (ℕ × ℕ × Bool)} {i : ℕ}
    (hJ : jw (init E) E = J₁ ++ unitJump (i, true) :: unitJump (i + 1, true) ::
      unitJump (i, true) :: J₂) :
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labels χ (init E) ∧
      word E' = wordOf (J₁ ++ unitJump (i + 1, true) :: unitJump (i, true) ::
        unitJump (i + 1, true) :: J₂) := by
  have hJ' : jw (init E) E = (J₁ ++ [(i + 1, i, false)]) ++
      (i + 2, i + 1, false) :: (i + 1, i, false) :: J₂ := by
    rw [hJ]
    simp [unitJump]
  obtain ⟨E₁, hv₁, hm₁, hs₁, hcol₁, hl₁, u, hJ₁⟩ := exists_merge hv hcol hJ' (by omega)
  rw [List.append_assoc, List.singleton_append] at hJ₁
  obtain ⟨L₁, L, rfl, hL₁, hL⟩ := exists_of_jw_eq_append hJ₁
  rcases L with _ | ⟨e, _ | ⟨f, L₂⟩⟩
  · simp [jw] at hL
  · simp [jw] at hL
  rw [jw, jw, List.cons.injEq, List.cons.injEq] at hL
  obtain ⟨hse, hsf, hL₂⟩ := hL
  obtain ⟨hr₁, he1, he2, hf1, hf2, hr₂⟩ := runs_append.mp hv₁.runs_init
  obtain ⟨⟨h1, h2, h3⟩, hfB, hf'B, hsf', hse'⟩ := sym_swap he1 he2 hf1 hf2 hse hsf
  have hstep := step_step_comm (after (init (L₁ ++ e :: f :: L₂)) L₁) (e := e) (f := f)
    (h1.trans h2).ne' (h2.trans h3).ne'
  have hv₂ : Valid (L₁ ++ f :: e :: L₂) := hv₁.swap
  have hap : Apart e f :=
    Or.inr (Or.inr (Or.inr ⟨lt_min (min_lt_of_right_lt (h1.trans h2)) (min_lt_of_right_lt h1),
      max_lt (lt_max_of_lt_left h3) (lt_max_of_lt_left (h2.trans h3))⟩))
  have hinit : init (L₁ ++ f :: e :: L₂) = init (L₁ ++ e :: f :: L₂) := by
    refine hv₂.init_eq_of_runs (runs_append.mpr ⟨hr₁, hfB, hf'B, ?_, ?_, ?_⟩) fun y hy => ?_
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h3.ne, he1⟩)
    · rw [step, Finset.mem_insert]
      rintro (h | h)
      · exact h1.ne' h
      · exact he2 (Finset.mem_of_mem_erase h)
    · rw [hstep]
      exact hr₂
    · have hy' := (Finset.mem_filter.mp hy).1
      simp only [List.mem_toFinset, List.map_append, List.map_cons, List.mem_append,
        List.mem_cons] at hy' ⊢
      tauto
  refine ⟨L₁ ++ f :: e :: L₂, hv₂, hm₁.trans hv₁ (moveEquiv_swap hv₁ hap), ?_,
    hcol₁.perm (List.Perm.append_left L₁ (List.Perm.swap f e L₂)), ?_, ?_⟩
  · rw [strands, hinit]
    exact hs₁
  · rw [hinit]
    exact hl₁
  · rw [word, hinit, jw_append, hL₁, jw, jw, hsf', hse', hstep, hL₂]
    simp [wordOf, unitJump, letters_add_two, letters_succ_left]

/-- Coloured lists of events whose braid words differ by a braid relation, and whose strands
have the same colours, are joined by labelled grid moves. -/
theorem joined_braid (hc : DenseColours χ) {s : ℕ} {u v : List (ℕ × Bool)} {i : ℕ}
    (hi : i + 2 < s) (hu : ∀ l ∈ u, l.1 + 1 < s) (hv : ∀ l ∈ v, l.1 + 1 < s)
    (L : List (Fin l)) :
    Joined χ (s, u ++ (i, true) :: (i + 1, true) :: (i, true) :: v) L
      (s, u ++ (i + 1, true) :: (i, true) :: (i + 1, true) :: v) L := by
  refine Joined.of_forall fun hL hinv => ?_
  have hw : ∀ l ∈ u ++ (i, true) :: (i + 1, true) :: (i, true) :: v, l.1 + 1 < s := by
    intro l hl
    simp only [List.mem_append, List.mem_cons] at hl
    rcases hl with hl | rfl | rfl | rfl | hl
    · exact hu l hl
    · simp only
      omega
    · simp only
      omega
    · simp only
      omega
    · exact hv l hl
  obtain ⟨E, hE, hsE, hcol, hlE, hJE⟩ := exists_valid_jw hc s _ hw L hL hinv
  have hJ : jw (init E) E = u.map unitJump ++ unitJump (i, true) :: unitJump (i + 1, true) ::
      unitJump (i, true) :: (v.map unitJump ++ closing s) := by
    rw [hJE]
    simp
  obtain ⟨E', hE', hm, hsE', hcol', hl', hwE'⟩ := exists_braid_move hE hcol hJ
  refine joined_of_exists hc hE hE' hcol hcol' hsE ?_ hlE (hsE'.trans hsE) ?_ (hl'.trans hlE) hm
  · rw [word, hJE, wordOf_map_unitJump_append_closing]
  · rw [hwE']
    have := wordOf_map_unitJump_append_closing s
      (u ++ (i + 1, true) :: (i, true) :: (i + 1, true) :: v)
    simpa using this

end Events

end Grid
