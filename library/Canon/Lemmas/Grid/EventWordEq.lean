/-
Two valid lists of events with the same braid word are joined by grid moves.
-/
import Canon.Lemmas.Grid.JumpWordOrder
import Canon.Lemmas.Grid.EventHop
import Canon.Lemmas.Grid.EventSplit
import Canon.Lemmas.Grid.EventRealise
import Canon.Lemmas.Grid.EventLabel

/-!
# Lists of events with the same braid word

Two valid coloured lists of real events with the same number of strands, the same colours of the
strands and the same braid word are joined by labelled grid moves: after splitting the jumps
into jumps with at most one crossing, the jumps without crossing of each list are inserted into
the other, which gives two lists with the same list of jumps and the same colours of the
columns.  Hence the relation `Grid.Events.Joined` is reflexive, symmetric and transitive, and
holds as soon as it holds for one pair of lists.
-/

namespace Grid

namespace Events

/-- A jump without crossing makes no crossing. -/
private theorem letters_self (p : ℕ) : letters p p = [] := by
  simp [letters]

/-- The jump of a crossing makes this crossing only. -/
private theorem letters_unitJump (l : ℕ × Bool) :
    letters (unitJump l).1 (unitJump l).2.1 = [l] := by
  obtain ⟨i, b⟩ := l
  cases b
  · simp [unitJump, letters, List.range'_one]
  · simp [unitJump, letters, List.range'_one]

/-- The crossings of a list of jumps that begins with a jump without crossing. -/
private theorem wordOf_cons_hop {j : ℕ × ℕ × Bool} (hj : j.1 = j.2.1)
    (J : List (ℕ × ℕ × Bool)) : wordOf (j :: J) = wordOf J := by
  simp [wordOf, ← hj, letters_self]

/-- The crossings of a list of jumps that begins with the jump of a crossing. -/
private theorem wordOf_cons_unitJump (l : ℕ × Bool) (J : List (ℕ × ℕ × Bool)) :
    wordOf (unitJump l :: J) = l :: wordOf J := by
  simp [wordOf, letters_unitJump]

/-- The crossings of two lists of jumps, one after the other. -/
theorem wordOf_append (J J' : List (ℕ × ℕ × Bool)) :
    wordOf (J ++ J') = wordOf J ++ wordOf J' := by
  simp [wordOf, List.flatMap_append]

/-- A jump to the next rank above makes one crossing with the sign `false`. -/
theorem letters_succ_right (i : ℕ) : letters i (i + 1) = [(i, false)] := by
  simp [letters]

/-- A jump to the next rank below makes one crossing with the sign `true`. -/
theorem letters_succ_left (i : ℕ) : letters (i + 1) i = [(i, true)] := by
  simp [letters]

/-- A jump of a valid list that makes at most one crossing is a jump without crossing or the
jump of a crossing. -/
private theorem hop_or_unitJump {E : List (ℝ × ℝ)} (hv : Valid E) {j : ℕ × ℕ × Bool}
    (hj : j ∈ jw (init E) E) (hu : j.1 ≤ j.2.1 + 1 ∧ j.2.1 ≤ j.1 + 1) :
    (j.1 = j.2.1 ∧ j.1 < strands E) ∨ ∃ l : ℕ × Bool, j = unitJump l := by
  obtain ⟨h1, h2⟩ := hv.flag_of_mem_jw hj
  obtain ⟨p, q, u⟩ := j
  simp only at h1 h2 hu ⊢
  rcases Nat.lt_trichotomy p q with h | h | h
  · refine Or.inr ⟨(p, false), ?_⟩
    have hq : q = p + 1 := by omega
    simp [unitJump, hq, h1 h]
  · exact Or.inl ⟨h, (hv.lt_of_mem_jw hj).1⟩
  · refine Or.inr ⟨(q, true), ?_⟩
    have hp : p = q + 1 := by omega
    simp [unitJump, hp, h2 h]

variable {l : ℕ} {χ : ℝ → Fin l}

/-- Two valid coloured lists of real events with the same number of strands and the same colours
of the strands are joined by labelled grid moves if their lists of jumps begin in the same way
and go on with jumps without crossing and jumps of single crossings that make the same
crossings. -/
private theorem moveEquiv_of_jw_eq_append (hc : DenseColours χ) (s n : ℕ) :
    ∀ (J J' P : List (ℕ × ℕ × Bool)) (E E' : List (ℝ × ℝ)), J.length + J'.length ≤ n →
      (∀ j ∈ J, (j.1 = j.2.1 ∧ j.1 < s) ∨ ∃ l : ℕ × Bool, j = unitJump l) →
      (∀ j ∈ J', (j.1 = j.2.1 ∧ j.1 < s) ∨ ∃ l : ℕ × Bool, j = unitJump l) →
      wordOf J = wordOf J' → Valid E → Valid E' → Coloured χ E → Coloured χ E' →
      labels χ (init E) = labels χ (init E') → strands E = s → strands E' = s →
      jw (init E) E = P ++ J → jw (init E') E' = P ++ J' → MoveEquiv χ E E' := by
  have base : ∀ (E E' : List (ℝ × ℝ)), Valid E → Valid E' → Coloured χ E → Coloured χ E' →
      labels χ (init E) = labels χ (init E') → jw (init E) E = jw (init E') E' →
      MoveEquiv χ E E' := fun E E' hE hE' hcol hcol' hl hjw =>
    moveEquiv_of_jw_eq hjw (Runs.map_colour_eq hE.runs_init hE'.runs_init hcol hcol' hjw hl)
  induction n with
  | zero =>
    intro J J' P E E' hn _ _ _ hE hE' hcol hcol' hl hs hs' hJ hJ'
    have h0 : J = [] := List.length_eq_zero_iff.1 (by omega)
    have h0' : J' = [] := List.length_eq_zero_iff.1 (by omega)
    subst h0 h0'
    exact base E E' hE hE' hcol hcol' hl (hJ.trans hJ'.symm)
  | succ n ih =>
    intro J J' P E E' hn hg hg' hw hE hE' hcol hcol' hl hs hs' hJ hJ'
    -- a jump without crossing at the head of the first list is inserted into the second one
    have left : ∀ (j : ℕ × ℕ × Bool) (Jt : List (ℕ × ℕ × Bool)), J = j :: Jt → j.1 = j.2.1 →
        j.1 < s → MoveEquiv χ E E' := by
      rintro ⟨p, q, b⟩ Jt rfl hpq hp
      simp only at hpq hp
      subst hpq
      obtain ⟨F, hF, hm, hsF, hcolF, hlF, hjF⟩ :=
        exists_insert_hop hc hE' hcol' hJ' (p := p) (hs'.symm ▸ hp) b
      have := ih Jt J' (P ++ [(p, p, b)]) E F (by simp at hn; omega)
        (fun j hj => hg j (List.mem_cons_of_mem _ hj)) hg'
        ((wordOf_cons_hop rfl Jt).symm.trans hw) hE hF hcol hcolF (hl.trans hlF.symm) hs
        (hsF.trans hs') (by rw [hJ]; simp) (by rw [hjF]; simp)
      exact this.trans hF hm.symm
    -- a jump without crossing at the head of the second list is inserted into the first one
    have right : ∀ (j : ℕ × ℕ × Bool) (Jt : List (ℕ × ℕ × Bool)), J' = j :: Jt → j.1 = j.2.1 →
        j.1 < s → MoveEquiv χ E E' := by
      rintro ⟨p, q, b⟩ Jt rfl hpq hp
      simp only at hpq hp
      subst hpq
      obtain ⟨F, hF, hm, hsF, hcolF, hlF, hjF⟩ :=
        exists_insert_hop hc hE hcol hJ (p := p) (hs.symm ▸ hp) b
      have := ih J Jt (P ++ [(p, p, b)]) F E' (by simp at hn; omega) hg
        (fun j hj => hg' j (List.mem_cons_of_mem _ hj))
        (hw.trans (wordOf_cons_hop rfl Jt)) hF hE' hcolF hcol' (hlF.trans hl) (hsF.trans hs) hs'
        (by rw [hjF]; simp) (by rw [hJ']; simp)
      exact hm.trans hF this
    rcases J with _ | ⟨j, Jt⟩
    · rcases J' with _ | ⟨j', Jt'⟩
      · exact base E E' hE hE' hcol hcol' hl (hJ.trans hJ'.symm)
      · rcases hg' j' List.mem_cons_self with ⟨h1, h2⟩ | ⟨l, rfl⟩
        · exact right j' Jt' rfl h1 h2
        · rw [wordOf_cons_unitJump] at hw
          exact absurd hw (by simp [wordOf])
    · rcases hg j List.mem_cons_self with ⟨h1, h2⟩ | ⟨l, rfl⟩
      · exact left j Jt rfl h1 h2
      · rcases J' with _ | ⟨j', Jt'⟩
        · rw [wordOf_cons_unitJump] at hw
          exact absurd hw (by simp [wordOf])
        · rcases hg' j' List.mem_cons_self with ⟨h1, h2⟩ | ⟨l', rfl⟩
          · exact right j' Jt' rfl h1 h2
          · rw [wordOf_cons_unitJump, wordOf_cons_unitJump] at hw
            obtain ⟨rfl, hwt⟩ := List.cons_eq_cons.1 hw
            exact ih Jt Jt' (P ++ [unitJump l]) E E' (by simp at hn; omega)
              (fun j hj => hg j (List.mem_cons_of_mem _ hj))
              (fun j hj => hg' j (List.mem_cons_of_mem _ hj)) hwt hE hE' hcol hcol' hl hs hs'
              (by rw [hJ]; simp) (by rw [hJ']; simp)

/-- Two valid coloured lists of real events with the same number of strands, the same colours of
the strands and the same braid word are joined by labelled grid moves. -/
theorem moveEquiv_of_word_eq (hc : DenseColours χ) {E E' : List (ℝ × ℝ)} (hE : Valid E)
    (hE' : Valid E') (hcol : Coloured χ E) (hcol' : Coloured χ E')
    (hs : strands E = strands E') (hw : word E = word E')
    (hl : labels χ (init E) = labels χ (init E')) : MoveEquiv χ E E' := by
  obtain ⟨F, hF, hm, hsF, hcolF, hlF, hwF, huF⟩ := exists_unit hc hE hcol
  obtain ⟨F', hF', hm', hsF', hcolF', hlF', hwF', huF'⟩ := exists_unit hc hE' hcol'
  have key : MoveEquiv χ F F' :=
    moveEquiv_of_jw_eq_append hc (strands E) _ (jw (init F) F) (jw (init F') F') [] F F' le_rfl
      (fun j hj => hsF ▸ hop_or_unitJump hF hj (huF j hj))
      (fun j hj => hs ▸ hsF' ▸ hop_or_unitJump hF' hj (huF' j hj))
      ((hwF.trans hw).trans hwF'.symm) hF hF' hcolF hcolF' ((hlF.trans hl).trans hlF'.symm) hsF
      (hsF'.trans hs.symm) rfl rfl
  exact (hm.trans hF key).trans hF' hm'.symm

/-- All valid coloured lists with a given number of strands, a given braid word and given
colours of the strands are joined to each other. -/
theorem Joined.refl (hc : DenseColours χ) (d : ℕ × List (ℕ × Bool)) (L : List (Fin l)) :
    Joined χ d L d L :=
  fun _ _ hE hE' hcol hcol' hs hw hl hs' hw' hl' =>
    moveEquiv_of_word_eq hc hE hE' hcol hcol' (hs.trans hs'.symm) (hw.trans hw'.symm)
      (hl.trans hl'.symm)

/-- The relation `Joined` is symmetric. -/
theorem Joined.symm {d d' : ℕ × List (ℕ × Bool)} {L L' : List (Fin l)}
    (h : Joined χ d L d' L') : Joined χ d' L' d L :=
  fun E E' hE hE' hcol hcol' hs hw hl hs' hw' hl' =>
    (h E' E hE' hE hcol' hcol hs' hw' hl' hs hw hl).symm

/-- The relation `Joined` is transitive through the strands, the word and the colours of a
valid coloured list. -/
theorem Joined.trans_of_valid {d d' d'' : ℕ × List (ℕ × Bool)} {L L' L'' : List (Fin l)}
    {M : List (ℝ × ℝ)} (hM : Valid M) (hcolM : Coloured χ M) (hsM : strands M = d'.1)
    (hwM : word M = d'.2) (hlM : labels χ (init M) = L') (h : Joined χ d L d' L')
    (h' : Joined χ d' L' d'' L'') : Joined χ d L d'' L'' := by
  intro E E'' hE hE'' hcol hcol'' hs hw hl hs'' hw'' hl''
  exact (h E M hE hM hcol hcolM hs hw hl hsM hwM hlM).trans hM
    (h' M E'' hM hE'' hcolM hcol'' hsM hwM hlM hs'' hw'' hl'')

/-- The relation `Joined` is transitive through a word of crossings on the right number of
strands and as many colours that the crossings of the word return to themselves. -/
theorem Joined.trans (hc : DenseColours χ) {d d' d'' : ℕ × List (ℕ × Bool)}
    {L L' L'' : List (Fin l)} (hd' : ∀ l ∈ d'.2, l.1 + 1 < d'.1) (hL' : L'.length = d'.1)
    (hinv : labelsAfter L' (d'.2.map unitJump) = L') (h : Joined χ d L d' L')
    (h' : Joined χ d' L' d'' L'') : Joined χ d L d'' L'' := by
  obtain ⟨M, hM, hsM, hcolM, hlM, hjM⟩ := exists_valid_jw hc d'.1 d'.2 hd' L' hL' hinv
  have hwM : word M = d'.2 := by
    rw [word, hjM, wordOf_map_unitJump_append_closing]
  exact Joined.trans_of_valid hM hcolM hsM hwM hlM h h'

/-- To show that the lists with the strands, the word and the colours `d`, `L` are joined to
those with `d'`, `L'`, one may assume that the colours `L` are as many as the strands and are
returned to themselves by the crossings of the word: otherwise there is no such list. -/
theorem Joined.of_forall {d d' : ℕ × List (ℕ × Bool)} {L L' : List (Fin l)}
    (h : L.length = d.1 → labelsAfter L (d.2.map unitJump) = L → Joined χ d L d' L') :
    Joined χ d L d' L' := by
  intro E E' hE hE' hcol hcol' hs hw hl hs' hw' hl'
  refine h ?_ ?_ E E' hE hE' hcol hcol' hs hw hl hs' hw' hl'
  · rw [← hl, length_labels_init, hs]
  · rw [← hl, ← hw]
    exact hE.labelsAfter_word hcol

/-- If one valid coloured list with the strands, the word and the colours `d`, `L` is joined by
labelled grid moves to one with `d'`, `L'`, then all of them are. -/
theorem joined_of_exists (hc : DenseColours χ) {d d' : ℕ × List (ℕ × Bool)}
    {L L' : List (Fin l)} {E E' : List (ℝ × ℝ)} (hE : Valid E)
    (hE' : Valid E') (hcol : Coloured χ E) (hcol' : Coloured χ E') (hs : strands E = d.1)
    (hw : word E = d.2) (hl : labels χ (init E) = L) (hs' : strands E' = d'.1)
    (hw' : word E' = d'.2) (hl' : labels χ (init E') = L') (h : MoveEquiv χ E E') :
    Joined χ d L d' L' := by
  intro F F' hF hF' hcolF hcolF' hsF hwF hlF hsF' hwF' hlF'
  have h1 : MoveEquiv χ F E :=
    moveEquiv_of_word_eq hc hF hE hcolF hcol (hsF.trans hs.symm) (hwF.trans hw.symm)
      (hlF.trans hl.symm)
  have h2 : MoveEquiv χ E' F' :=
    moveEquiv_of_word_eq hc hE' hF' hcol' hcolF' (hs'.trans hsF'.symm) (hw'.trans hwF'.symm)
      (hl'.trans hlF'.symm)
  exact (h1.trans hE h).trans hE' h2

end Events

end Grid
