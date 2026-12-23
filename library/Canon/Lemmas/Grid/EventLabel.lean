/-
The colours of the strands of a list of events, listed by rank.
-/
import Canon.Lemmas.Grid.EventState
import Canon.Lemmas.Grid.JumpWordOrder

/-!
# The colours of the strands of a list of events

For a colouring of the heights under which every event joins two heights of one colour, the
colours of the rows that carry a strand, listed from the lowest row to the highest, change
along a list of events as its jumps say: a jump from the rank `p` to the rank `q` takes the
colour at the place `p` out of the list and puts it in again at the place `q`.  Hence the
colours of the strands on the left of the first column and the list of the jumps determine the
colour of every column, the colours return to themselves along a valid list, and a rotation of
the list changes them by the jumps that are moved.
-/

namespace Grid

namespace Events

variable {H κ : Type*} [LinearOrder H] {χ : H → κ}

/-- There are as many colours as rows. -/
theorem length_labels (χ : H → κ) (A : Finset H) : (labels χ A).length = A.card := by
  simp [labels]

/-- The colours of the strands on the left of the first column are as many as the strands. -/
theorem length_labels_init (χ : H → κ) (E : List (H × H)) :
    (labels χ (init E)).length = strands E :=
  length_labels χ (init E)

/-- The sorted list of a finite set splits at a row `x` of the set: the rows below `x`, in number
the rank of `x`, then `x`, then the rows above `x`; without `x` it is the sorted list of the set
without `x`. -/
theorem exists_sort_eq_append {A : Finset H} {x : H} (hx : x ∈ A) :
    ∃ l₁ l₂ : List H, A.sort = l₁ ++ x :: l₂ ∧ (A.erase x).sort = l₁ ++ l₂ ∧
      rank A x = l₁.length ∧ rank (A.erase x) x = l₁.length ∧ ∀ z ∈ l₂, x < z := by
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem ((Finset.mem_sort (fun a b : H => a ≤ b)).2 hx)
  have hs : (l₁ ++ x :: l₂).Pairwise (· < ·) := hL ▸ (Finset.sortedLT_sort A).pairwise
  have hnd : (l₁ ++ x :: l₂).Nodup := hL ▸ Finset.sort_nodup A _
  have hmem : ∀ z, z ∈ A ↔ z ∈ l₁ ∨ z = x ∨ z ∈ l₂ := fun z => by
    rw [← Finset.mem_sort (fun a b : H => a ≤ b), hL, List.mem_append, List.mem_cons]
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨hs₁, ⟨hx₂, hs₂⟩, h₁₂⟩ := hs
  have h₁ : ∀ z ∈ l₁, z < x := fun z hz => h₁₂ z hz x List.mem_cons_self
  have hnd₁ : l₁.Nodup := (List.nodup_append.1 hnd).1
  have hcard : ∀ s : Finset H, (∀ z, z ∈ s ↔ z ∈ l₁) → s.card = l₁.length := fun s hs => by
    rw [← List.toFinset_card_of_nodup hnd₁]
    exact congrArg Finset.card (Finset.ext fun z => by rw [hs, List.mem_toFinset])
  refine ⟨l₁, l₂, hL, ?_, ?_, ?_, hx₂⟩
  · have hnd' : (l₁ ++ l₂).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      exact ⟨hnd.1, (List.nodup_cons.1 hnd.2.1).2,
        fun a ha b hb => hnd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hfin : (l₁ ++ l₂).toFinset = A.erase x := by
      ext z
      rw [List.mem_toFinset, List.mem_append, Finset.mem_erase, hmem]
      constructor
      · rintro (hz | hz)
        · exact ⟨(h₁ z hz).ne, Or.inl hz⟩
        · exact ⟨(hx₂ z hz).ne', Or.inr (Or.inr hz)⟩
      · rintro ⟨hne, hz | hz | hz⟩
        · exact Or.inl hz
        · exact absurd hz hne
        · exact Or.inr hz
    rw [← hfin, List.toFinset_sort (fun a b : H => a ≤ b) hnd', List.pairwise_append]
    exact ⟨hs₁.imp le_of_lt, hs₂.imp le_of_lt, fun a ha b hb =>
      (h₁₂ a ha b (List.mem_cons_of_mem _ hb)).le⟩
  · refine hcard _ fun z => ?_
    rw [Finset.mem_filter, hmem]
    constructor
    · rintro ⟨hz | hz | hz, hlt⟩
      · exact hz
      · exact absurd hlt (hz ▸ lt_irrefl _)
      · exact absurd hlt (lt_asymm (hx₂ z hz))
    · exact fun hz => ⟨Or.inl hz, h₁ z hz⟩
  · refine hcard _ fun z => ?_
    rw [Finset.mem_filter, Finset.mem_erase, hmem]
    constructor
    · rintro ⟨⟨hne, hz | hz | hz⟩, hlt⟩
      · exact hz
      · exact absurd hz hne
      · exact absurd hlt (lt_asymm (hx₂ z hz))
    · exact fun hz => ⟨⟨(h₁ z hz).ne, Or.inl hz⟩, h₁ z hz⟩

/-- The colour of a row of `A` stands in the list of the colours at the rank of the row. -/
theorem getElem?_labels {A : Finset H} {x : H} (hx : x ∈ A) :
    (labels χ A)[rank A x]? = some (χ x) := by
  obtain ⟨l₁, l₂, hL, -, hr, -, -⟩ := exists_sort_eq_append hx
  rw [labels, hL, hr, List.map_append, List.map_cons,
    List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self,
    List.getElem?_cons_zero]

/-- An event that joins two heights of one colour changes the colours of the strands as its
jump says. -/
theorem labels_step {A : Finset H} {e : H × H} (h1 : e.1 ∈ A) (h2 : e.2 ∉ A)
    (hχ : χ e.1 = χ e.2) : labels χ (step A e) = labelStep (labels χ A) (sym A e) := by
  obtain ⟨l₁, l₂, hL, hL', hr, -, -⟩ := exists_sort_eq_append h1
  have h2' : e.2 ∉ A.erase e.1 := fun h => h2 (Finset.mem_of_mem_erase h)
  obtain ⟨m₁, m₂, hM, hM', -, hr', -⟩ :=
    exists_sort_eq_append (Finset.mem_insert_self e.2 (A.erase e.1))
  rw [Finset.erase_insert h2'] at hM' hr'
  have hsym : sym A e = (l₁.length, m₁.length, decide (e.1 < e.2)) := by
    rw [← hr, ← hr']
    rfl
  have hlen : l₁.length < (labels χ A).length := by
    rw [labels, hL]
    simp
  have hget : (labels χ A)[l₁.length] = χ e.1 := by
    have := getElem?_labels (χ := χ) h1
    rw [hr, List.getElem?_eq_getElem hlen] at this
    exact Option.some.inj this
  have herase : (labels χ A).eraseIdx l₁.length = (m₁ ++ m₂).map χ := by
    rw [labels, List.eraseIdx_map, hL, ← hM', hL', List.eraseIdx_append_of_length_le le_rfl,
      Nat.sub_self, List.eraseIdx_cons_zero]
  have hins : ∀ m : List H, (m ++ m₂).insertIdx m.length e.2 = m ++ e.2 :: m₂ := fun m => by
    induction m with
    | nil => rfl
    | cons a m ih => simp [List.insertIdx_succ_cons, ih]
  rw [hsym, labelStep, dif_pos hlen, hget, herase, hχ, ← List.map_insertIdx, step, labels, hM,
    hins]

/-- A coloured list of events changes the colours of the strands as its jumps say. -/
theorem Runs.labels_after {A : Finset H} {E : List (H × H)} (hr : Runs A E)
    (hcol : Coloured χ E) : labels χ (after A E) = labelsAfter (labels χ A) (jw A E) := by
  induction E generalizing A with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨h1, h2, h3⟩ := hr
    rw [coloured_cons] at hcol
    rw [after_cons, jw, labelsAfter_cons, ← labels_step h1 h2 hcol.1]
    exact ih h3 hcol.2

/-- Two coloured lists of events with the same jumps and the same colours of the strands
before their first events leave heights of the same colours, one event after the other. -/
theorem Runs.map_colour_eq {H' : Type*} [LinearOrder H'] {χ' : H' → κ} {A : Finset H}
    {A' : Finset H'} {E : List (H × H)} {E' : List (H' × H')} (hr : Runs A E) (hr' : Runs A' E')
    (hcol : Coloured χ E) (hcol' : Coloured χ' E') (hjw : jw A E = jw A' E')
    (hl : labels χ A = labels χ' A') :
    E.map (fun e => χ e.1) = E'.map fun e => χ' e.1 := by
  induction E generalizing A A' E' with
  | nil =>
    cases E' with
    | nil => rfl
    | cons e' E' => simp [jw] at hjw
  | cons e E ih =>
    cases E' with
    | nil => simp [jw] at hjw
    | cons e' E' =>
      obtain ⟨h1, h2, h3⟩ := hr
      obtain ⟨h1', h2', h3'⟩ := hr'
      rw [coloured_cons] at hcol hcol'
      simp only [jw, List.cons.injEq] at hjw
      obtain ⟨hs, hjw'⟩ := hjw
      have hc1 : χ e.1 = χ' e'.1 := by
        have a := getElem?_labels (χ := χ) h1
        have a' := getElem?_labels (χ := χ') h1'
        have hrk : rank A e.1 = rank A' e'.1 := congrArg Prod.fst hs
        rw [hl, hrk, a'] at a
        exact (Option.some.inj a).symm
      have hl' : labels χ (step A e) = labels χ' (step A' e') := by
        rw [labels_step h1 h2 hcol.1, labels_step h1' h2' hcol'.1, hl, hs]
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨hc1, ih h3 h3' hcol.2 hcol'.2 hjw' hl'⟩

/-- Along a valid coloured list of events the colours of the strands return to themselves. -/
theorem Valid.labelsAfter_init {E : List (H × H)} (hv : Valid E) (hcol : Coloured χ E) :
    labelsAfter (labels χ (init E)) (jw (init E) E) = labels χ (init E) := by
  rw [← hv.runs_init.labels_after hcol, hv.after_init]

/-- The colours of the strands of a rotated valid coloured list are those of the list after
the jumps of the events that are moved to the end. -/
theorem Valid.labels_init_rotate {L₁ L₂ : List (H × H)} (hv : Valid (L₁ ++ L₂))
    (hcol : Coloured χ (L₁ ++ L₂)) :
    labels χ (init (L₂ ++ L₁)) =
      labelsAfter (labels χ (init (L₁ ++ L₂))) (jw (init (L₁ ++ L₂)) L₁) := by
  rw [hv.init_rotate]
  exact (runs_append.1 hv.runs_init).1.labels_after (coloured_append.1 hcol).1

/-- A new row above all the rows of `A` adds its colour at the end of the list of the
colours. -/
theorem labels_insert_of_forall_lt {A : Finset H} {h : H} (hA : ∀ y ∈ A, y < h) :
    labels χ (insert h A) = labels χ A ++ [χ h] := by
  have hh : h ∉ A := fun hm => lt_irrefl h (hA h hm)
  obtain ⟨m₁, m₂, hM, hM', -, -, hgt⟩ := exists_sort_eq_append (Finset.mem_insert_self h A)
  rw [Finset.erase_insert hh] at hM'
  have hm₂ : m₂ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro z hz
    have hzA : z ∈ A := by
      rw [← Finset.mem_sort (fun a b : H => a ≤ b), hM']
      exact List.mem_append_right _ hz
    exact lt_asymm (hgt z hz) (hA z hzA)
  subst hm₂
  rw [labels, labels, hM, hM', List.append_nil, List.map_append, List.map_cons, List.map_nil]

/-- A jump between two ranks that exist does not change the number of the colours. -/
theorem length_labelStep {L : List κ} {j : ℕ × ℕ × Bool} (h : j.2.1 < L.length) :
    (labelStep L j).length = L.length := by
  unfold labelStep
  split_ifs with h1
  · rw [List.length_insertIdx_of_le_length (by rw [List.length_eraseIdx_of_lt h1]; omega),
      List.length_eraseIdx_of_lt h1]
    omega
  · rfl

/-- A jump without crossing does not change the colours of the strands. -/
theorem labelStep_hop (L : List κ) (p : ℕ) (b : Bool) : labelStep L (p, p, b) = L := by
  unfold labelStep
  split_ifs with h1
  · exact List.insertIdx_eraseIdx_getElem h1
  · rfl

/-- Two jumps one after the other, the second from the rank where the first one ends, are one
jump. -/
theorem labelStep_labelStep {L : List κ} {p m : ℕ} (q : ℕ) (b₁ b₂ b₃ : Bool)
    (hp : p < L.length) (hm : m < L.length) :
    labelStep (labelStep L (p, m, b₁)) (m, q, b₂) = labelStep L (p, q, b₃) := by
  have hlen : (labelStep L (p, m, b₁)).length = L.length := length_labelStep hm
  have h1 : labelStep L (p, m, b₁) = (L.eraseIdx p).insertIdx m L[p] := dif_pos hp
  have hm' : m < ((L.eraseIdx p).insertIdx m L[p]).length := by rw [← h1, hlen]; exact hm
  have h2 : labelStep ((L.eraseIdx p).insertIdx m L[p]) (m, q, b₂) =
      ((((L.eraseIdx p).insertIdx m L[p]).eraseIdx m).insertIdx q
        ((L.eraseIdx p).insertIdx m L[p])[m]) := dif_pos hm'
  have h3 : labelStep L (p, q, b₃) = (L.eraseIdx p).insertIdx q L[p] := dif_pos hp
  rw [h1, h2, List.eraseIdx_insertIdx_self, List.getElem_insertIdx_self hm', h3]

/-- The jump of a crossing of two strands of one colour does not change the colours of the
strands. -/
theorem labelStep_unitJump_of_eq {L : List κ} {i : ℕ} (b : Bool) (h1 : i + 1 < L.length)
    (h : L[i]? = L[i + 1]?) : labelStep L (unitJump (i, b)) = L := by
  have hi : i < L.length := by omega
  have he : L[i] = L[i + 1] := by
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem h1] at h
    exact Option.some.inj h
  cases b with
  | false =>
    have h2 : labelStep L (unitJump (i, false)) = (L.eraseIdx i).insertIdx (i + 1) L[i] :=
      dif_pos hi
    rw [h2]
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_insertIdx, List.getElem?_eraseIdx]
    rcases Nat.lt_trichotomy n i with hn | hn | hn
    · rw [if_pos (by omega), if_pos hn]
    · subst hn
      rw [if_pos (by omega), if_neg (by omega), ← h]
    · by_cases hn' : n = i + 1
      · subst hn'
        rw [if_neg (by omega), if_pos rfl,
          if_pos (by rw [List.length_eraseIdx_of_lt hi]; omega), List.getElem?_eq_getElem h1, he]
      · rw [if_neg (by omega), if_neg hn', List.getElem?_eraseIdx, if_neg (by omega)]
        congr 1
        omega
  | true =>
    have h2 : labelStep L (unitJump (i, true)) = (L.eraseIdx (i + 1)).insertIdx i L[i + 1] :=
      dif_pos h1
    rw [h2]
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_insertIdx, List.getElem?_eraseIdx]
    rcases Nat.lt_trichotomy n i with hn | hn | hn
    · rw [if_pos hn, if_pos (by omega)]
    · subst hn
      rw [if_neg (by omega), if_pos rfl,
        if_pos (by rw [List.length_eraseIdx_of_lt h1]; omega), List.getElem?_eq_getElem hi, he]
    · rw [if_neg (by omega), if_neg (by omega), List.getElem?_eraseIdx]
      by_cases hn' : n = i + 1
      · subst hn'
        rw [if_pos (by omega)]
        simp only [Nat.add_sub_cancel]
        exact h
      · rw [if_neg (by omega)]
        congr 1
        omega

/-- The crossings of an upward jump: those of the jump to the rank below, and one more. -/
theorem letters_add_succ (p d : ℕ) :
    letters p (p + (d + 1)) = letters p (p + d) ++ [(p + d, false)] := by
  unfold letters
  rw [if_pos (by omega), if_pos (by omega), show p + (d + 1) - p = d + 1 by omega,
    show p + d - p = d by omega, List.range'_concat, List.map_append, Nat.one_mul]
  rfl

/-- The crossings of a downward jump: the first one, and those of the jump from the rank
below. -/
theorem letters_succ_add (q d : ℕ) :
    letters (q + (d + 1)) q = (q + d, true) :: letters (q + d) q := by
  have h1 : letters (q + (d + 1)) q =
      (q + d, true) :: (List.range' q d).reverse.map fun i => (i, true) := by
    unfold letters
    rw [if_neg (by omega), show q + (d + 1) - q = d + 1 by omega, List.range'_concat,
      List.reverse_append, Nat.one_mul]
    rfl
  rw [h1]
  congr 1
  unfold letters
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [if_neg (by omega), show q + d - q = d by omega]

/-- An upward jump changes the colours of the strands as its crossings do, one after the
other. -/
theorem labelStep_eq_labelsAfter_letters_up (d : ℕ) {L : List κ} {p : ℕ} (b : Bool)
    (h : p + d < L.length) :
    labelStep L (p, p + d, b) = labelsAfter L ((letters p (p + d)).map unitJump) := by
  induction d with
  | zero =>
    have h0 : letters p (p + 0) = [] := by simp [letters]
    rw [h0]
    exact labelStep_hop L p b
  | succ d ih =>
    rw [letters_add_succ, List.map_append, labelsAfter_append, ← ih (by omega)]
    exact (labelStep_labelStep (p + (d + 1)) b true b (by omega) (by omega)).symm

/-- A downward jump changes the colours of the strands as its crossings do, one after the
other. -/
theorem labelStep_eq_labelsAfter_letters_down (d : ℕ) {L : List κ} {q : ℕ} (b : Bool)
    (h : q + d < L.length) :
    labelStep L (q + d, q, b) = labelsAfter L ((letters (q + d) q).map unitJump) := by
  induction d generalizing L with
  | zero =>
    have h0 : letters (q + 0) q = [] := by simp [letters]
    rw [h0]
    exact labelStep_hop L q b
  | succ d ih =>
    have hlen : (labelStep L (q + (d + 1), q + d, false)).length = L.length :=
      length_labelStep (by show q + d < L.length; omega)
    rw [letters_succ_add, List.map_cons, labelsAfter_cons]
    have hu : unitJump (q + d, true) = (q + (d + 1), q + d, false) := rfl
    rw [hu, ← ih (L := labelStep L (q + (d + 1), q + d, false)) (by rw [hlen]; omega)]
    exact (labelStep_labelStep q false b b (by omega) (by omega)).symm

/-- A jump changes the colours of the strands as its crossings do, one after the other. -/
theorem labelStep_eq_labelsAfter_letters {L : List κ} {j : ℕ × ℕ × Bool} (h1 : j.1 < L.length)
    (h2 : j.2.1 < L.length) :
    labelStep L j = labelsAfter L ((letters j.1 j.2.1).map unitJump) := by
  obtain ⟨p, q, b⟩ := j
  rcases Nat.le_total p q with hpq | hpq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    exact labelStep_eq_labelsAfter_letters_up d b h2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    exact labelStep_eq_labelsAfter_letters_down d b h1

/-- A list of jumps changes the colours of the strands as the crossings of its braid word do,
one after the other. -/
theorem labelsAfter_eq_labelsAfter_wordOf {L : List κ} {J : List (ℕ × ℕ × Bool)}
    (hJ : ∀ j ∈ J, j.1 < L.length ∧ j.2.1 < L.length) :
    labelsAfter L J = labelsAfter L ((wordOf J).map unitJump) := by
  induction J generalizing L with
  | nil => rfl
  | cons j J ih =>
    have hj := hJ j List.mem_cons_self
    have hlen : (labelStep L j).length = L.length := length_labelStep hj.2
    have hw : wordOf (j :: J) = letters j.1 j.2.1 ++ wordOf J := List.flatMap_cons
    rw [labelsAfter_cons, hw, List.map_append, labelsAfter_append,
      ← labelStep_eq_labelsAfter_letters hj.1 hj.2]
    exact ih fun j' hj' => by
      rw [hlen]
      exact hJ j' (List.mem_cons_of_mem _ hj')

/-- Inserting into the first part of a list does not change the part that follows. -/
theorem insertIdx_append_of_le_length {l : List κ} (M : List κ) {q : ℕ} (a : κ)
    (hq : q ≤ l.length) : (l ++ M).insertIdx q a = l.insertIdx q a ++ M := by
  induction l generalizing q with
  | nil =>
    obtain rfl : q = 0 := by simpa using hq
    rfl
  | cons x l ih =>
    cases q with
    | zero => rfl
    | succ q =>
      rw [List.cons_append, List.insertIdx_succ_cons, List.insertIdx_succ_cons,
        ih (by simpa using hq), List.cons_append]

/-- A jump between the ranks of the first colours of a list does not change the colours that
follow them. -/
theorem labelStep_append_of_lt {L : List κ} (M : List κ) {j : ℕ × ℕ × Bool}
    (h1 : j.1 < L.length) (h2 : j.2.1 < L.length) :
    labelStep (L ++ M) j = labelStep L j ++ M := by
  have h1' : j.1 < (L ++ M).length := by rw [List.length_append]; omega
  have e1 : labelStep (L ++ M) j = ((L ++ M).eraseIdx j.1).insertIdx j.2.1 (L ++ M)[j.1] :=
    dif_pos h1'
  have e2 : labelStep L j = (L.eraseIdx j.1).insertIdx j.2.1 L[j.1] := dif_pos h1
  rw [e1, e2, List.eraseIdx_append_of_lt_length h1, List.getElem_append_left h1,
    insertIdx_append_of_le_length M _ (by rw [List.length_eraseIdx_of_lt h1]; omega)]

/-- Jumps between the ranks of the first colours of a list do not change the colours that
follow them. -/
theorem labelsAfter_append_of_lt {L M : List κ} {J : List (ℕ × ℕ × Bool)}
    (hJ : ∀ j ∈ J, j.1 < L.length ∧ j.2.1 < L.length) :
    labelsAfter (L ++ M) J = labelsAfter L J ++ M := by
  induction J generalizing L with
  | nil => rfl
  | cons j J ih =>
    have hj := hJ j List.mem_cons_self
    have hlen : (labelStep L j).length = L.length := length_labelStep hj.2
    rw [labelsAfter_cons, labelsAfter_cons, labelStep_append_of_lt M hj.1 hj.2]
    exact ih fun j' hj' => by
      rw [hlen]
      exact hJ j' (List.mem_cons_of_mem _ hj')

/-- If the highest strand has the colour of the strand below it, the crossing of these two
strands does not change the colours: here the colours are `s ≥ 1` colours followed by the last
of them once more. -/
theorem labelStep_unitJump_append_drop {L : List κ} {s : ℕ} (b : Bool) (hs : 1 ≤ s)
    (hL : L.length = s) :
    labelStep (L ++ L.drop (s - 1)) (unitJump (s - 1, b)) = L ++ L.drop (s - 1) := by
  have hlt : s - 1 < L.length := by omega
  have hdrop : L.drop (s - 1) = [L[s - 1]] := by
    rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega)]
  refine labelStep_unitJump_of_eq b
    (by rw [List.length_append, hdrop, List.length_singleton]; omega) ?_
  rw [hdrop, List.getElem?_append_left hlt, List.getElem?_append_right (by omega),
    List.getElem?_eq_getElem hlt]
  have : s - 1 + 1 - L.length = 0 := by omega
  rw [this]
  rfl

/-- If a list of jumps returns the colours of the strands to themselves, then so does the list
with its first jump moved to the end, for the colours after that jump. -/
theorem labelsAfter_rotate {L : List κ} {j : ℕ × ℕ × Bool} {J : List (ℕ × ℕ × Bool)}
    (h : labelsAfter L (j :: J) = L) :
    labelsAfter (labelStep L j) (J ++ [j]) = labelStep L j := by
  rw [labelsAfter_append, ← labelsAfter_cons, h]
  rfl

/-- The colours of the rows of `A` are the colours of its elements in increasing order. -/
theorem labels_eq_ofFn (χ : H → κ) (A : Finset H) :
    labels χ A = List.ofFn fun a : Fin A.card => χ (A.orderEmbOfFin rfl a) := by
  apply List.ext_getElem
  · simp [labels]
  · intro k h1 h2
    simp [labels, Finset.orderEmbOfFin_apply]

/-- The crossings of the braid word of a valid coloured list of events return the colours of
its strands to themselves. -/
theorem Valid.labelsAfter_word {E : List (H × H)} (hv : Valid E) (hcol : Coloured χ E) :
    labelsAfter (labels χ (init E)) ((word E).map unitJump) = labels χ (init E) := by
  have h := labelsAfter_eq_labelsAfter_wordOf (L := labels χ (init E)) (J := jw (init E) E)
    fun j hj => by
      rw [length_labels_init]
      exact hv.lt_of_mem_jw hj
  exact h.symm.trans (hv.labelsAfter_init hcol)

end Events

end Grid
