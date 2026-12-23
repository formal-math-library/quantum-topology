/-
Every braid word is the word of a valid list of events.
-/
import Canon.Lemmas.Grid.EventLabel
import Mathlib.Data.Finset.Order

/-!
# Lists of events with a given braid word

For every number `s` of strands and every word `w` of crossings at positions smaller than
`s - 1` there is a valid list of real events with `s` strands whose jumps are the single
crossings of `w`, one after the other, followed by jumps without crossings.  For a colouring
of the heights all of whose colours occur between any two heights, the strands may be given
any colours that the crossings of `w` return to themselves, and every event of the list then
joins two heights of one colour.

The list is built on increasing lists of real heights: the rows that carry a strand are kept as
an increasing list, every crossing is made by a jump of one strand over its neighbour to a new
height of the same colour, and at the end every strand jumps to a height of its colour above
all the others and then back to its first height, so that every height is left once and reached
once.
-/

namespace Grid

namespace Events

variable {κ : Type*} {χ : ℝ → κ}

/-- For a colouring whose colours all occur between any two heights, every colour occurs
between two given heights outside a given finite set. -/
private theorem exists_colour_notMem (hc : DenseColours χ) (i : κ) (U : Finset ℝ) :
    ∀ a b : ℝ, a < b → ∃ h, a < h ∧ h < b ∧ h ∉ U ∧ χ h = i := by
  induction U using Finset.induction_on with
  | empty =>
    intro a b hab
    obtain ⟨h, h1, h2, h3⟩ := hc i a b hab
    exact ⟨h, h1, h2, Finset.notMem_empty h, h3⟩
  | insert u U _ ih =>
    intro a b hab
    obtain ⟨h, h1, h2, h3, h4⟩ := ih a b hab
    by_cases hu : h = u
    · obtain ⟨h', k1, k2, k3, k4⟩ := ih a h h1
      refine ⟨h', k1, k2.trans h2, ?_, k4⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h0 => k2.ne (h0.trans hu.symm), k3⟩
    · refine ⟨h, h1, h2, ?_, h4⟩
      rw [Finset.mem_insert, not_or]
      exact ⟨hu, h3⟩

/-- The colours of the rows of an increasing list, from the lowest row to the highest, are
the colours of its entries. -/
private theorem labels_toFinset {P : List ℝ} (hP : P.Pairwise (· < ·)) :
    labels χ P.toFinset = P.map χ := by
  unfold labels
  rw [(List.toFinset_sort (· ≤ ·) (hP.imp ne_of_lt)).2 (hP.imp le_of_lt)]

/-- For a colouring whose colours all occur between any two heights there is an increasing
sequence of heights above a given height with prescribed colours. -/
private theorem exists_strictMono_colour (hc : DenseColours χ) (col : ℕ → κ) (M : ℝ) :
    ∃ f : ℕ → ℝ, StrictMono f ∧ (∀ r, M < f r) ∧ ∀ r, χ (f r) = col r := by
  have hstep : ∀ (a : ℝ) (i : κ), ∃ h, a < h ∧ χ h = i := fun a i => by
    obtain ⟨h, h1, -, h3⟩ := hc i a (a + 1) (lt_add_one a)
    exact ⟨h, h1, h3⟩
  choose nxt hnxt1 hnxt2 using hstep
  obtain ⟨f, hf0, hfs⟩ : ∃ f : ℕ → ℝ, f 0 = nxt M (col 0) ∧
      ∀ r, f (r + 1) = nxt (f r) (col (r + 1)) :=
    ⟨fun r => Nat.rec (nxt M (col 0)) (fun r prev => nxt prev (col (r + 1))) r, rfl,
      fun _ => rfl⟩
  have hmono : StrictMono f := strictMono_nat_of_lt_succ fun r => by
    rw [hfs]
    exact hnxt1 _ _
  refine ⟨f, hmono, fun r => ?_, fun r => ?_⟩
  · have h0 : M < f 0 := by
      rw [hf0]
      exact hnxt1 _ _
    exact h0.trans_le (hmono.monotone (Nat.zero_le r))
  · cases r with
    | zero =>
      rw [hf0]
      exact hnxt2 _ _
    | succ r =>
      rw [hfs]
      exact hnxt2 _ _

/-- The number of the elements below `v` in a list whose first part lies below `v` and whose
second part does not. -/
private theorem card_filter_lt_append {P Q : List ℝ} {v : ℝ} (hP : P.Nodup)
    (h₁ : ∀ z ∈ P, z < v) (h₂ : ∀ z ∈ Q, ¬ z < v) :
    ((P ++ Q).toFinset.filter (· < v)).card = P.length := by
  have h : (P ++ Q).toFinset.filter (· < v) = P.toFinset := by
    ext z
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append]
    constructor
    · rintro ⟨h | h, hz⟩
      · exact h
      · exact absurd hz (h₂ z h)
    · intro h
      exact ⟨Or.inl h, h₁ z h⟩
  rw [h, List.toFinset_card_of_nodup hP]

/-- An increasing list around one of its elements. -/
private theorem pairwise_lt_insert {P Q : List ℝ} {x : ℝ} :
    (P ++ x :: Q).Pairwise (· < ·) ↔ P.Pairwise (· < ·) ∧ Q.Pairwise (· < ·) ∧
      (∀ p ∈ P, p < x) ∧ (∀ q ∈ Q, x < q) ∧ ∀ p ∈ P, ∀ q ∈ Q, p < q := by
  rw [List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨hP, ⟨hx, hQ⟩, h⟩
    exact ⟨hP, hQ, fun p hp => h p hp x List.mem_cons_self, hx,
      fun p hp q hq => h p hp q (List.mem_cons_of_mem _ hq)⟩
  · rintro ⟨hP, hQ, hPx, hxQ, hPQ⟩
    refine ⟨hP, ⟨hxQ, hQ⟩, fun p hp q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hPx p hp
    · exact hPQ p hp q hq

/-- One event read on increasing lists: if the rows that carry a strand are the increasing list
`P ++ x :: Q` and the strand of the row `x` jumps to a new row `h`, which makes the increasing
list `P' ++ h :: Q'` with the other rows, then the jump is from the rank `P.length` to the rank
`P'.length`. -/
private theorem step_sorted {P Q P' Q' : List ℝ} {x h : ℝ}
    (hL : (P ++ x :: Q).Pairwise (· < ·)) (hL' : (P' ++ h :: Q').Pairwise (· < ·))
    (hPQ : P' ++ Q' = P ++ Q) (hx : h ≠ x) :
    x ∈ (P ++ x :: Q).toFinset ∧ h ∉ (P ++ x :: Q).toFinset ∧
      step (P ++ x :: Q).toFinset (x, h) = (P' ++ h :: Q').toFinset ∧
      sym (P ++ x :: Q).toFinset (x, h) = (P.length, P'.length, decide (x < h)) := by
  obtain ⟨hP, hQ, hPx, hxQ, hPQlt⟩ := pairwise_lt_insert.1 hL
  obtain ⟨hP', hQ', hPh, hhQ, hPQlt'⟩ := pairwise_lt_insert.1 hL'
  have hxP : x ∉ P := fun hmem => lt_irrefl _ (hPx x hmem)
  have hxQ' : x ∉ Q := fun hmem => lt_irrefl _ (hxQ x hmem)
  have hhP : h ∉ P' := fun hmem => lt_irrefl _ (hPh h hmem)
  have hhQ' : h ∉ Q' := fun hmem => lt_irrefl _ (hhQ h hmem)
  have hh : h ∉ P ++ Q := by
    rw [← hPQ, List.mem_append]
    exact fun hmem => hmem.elim hhP hhQ'
  have herase : (P ++ x :: Q).toFinset.erase x = (P' ++ Q').toFinset := by
    rw [hPQ]
    ext z
    simp only [Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨hz, h | h | h⟩
      · exact Or.inl h
      · exact absurd h hz
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨fun hz => hxP (hz ▸ h), Or.inl h⟩
      · exact ⟨fun hz => hxQ' (hz ▸ h), Or.inr (Or.inr h)⟩
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.mem_toFinset, List.mem_append, List.mem_cons]
    rw [List.mem_append] at hh
    rintro (h | h | h)
    · exact hh (Or.inl h)
    · exact hx h
    · exact hh (Or.inr h)
  · unfold step
    rw [herase]
    ext z
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  · unfold sym
    rw [herase]
    have e1 : ((P ++ x :: Q).toFinset.filter (· < x)).card = P.length :=
      card_filter_lt_append hP.nodup hPx (by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact lt_irrefl _
        · exact (hxQ z hz).not_gt)
    have e2 : ((P' ++ Q').toFinset.filter (· < h)).card = P'.length :=
      card_filter_lt_append hP'.nodup hPh (fun z hz => (hhQ z hz).not_gt)
    simp only [e1, e2]

/-- A height of a given colour above `y`, below all the heights of the list `Q` and outside
the finite set `U`. -/
private theorem exists_above (hc : DenseColours χ) (i : κ) (y : ℝ) (Q : List ℝ) (U : Finset ℝ)
    (hQ : ∀ q ∈ Q, y < q) : ∃ h, y < h ∧ (∀ q ∈ Q, h < q) ∧ h ∉ U ∧ χ h = i := by
  have hz : ∃ z, y < z ∧ ∀ q ∈ Q, z ≤ q := by
    induction Q with
    | nil => exact ⟨y + 1, lt_add_one y, by simp⟩
    | cons a Q ih =>
      obtain ⟨z, hz, hzQ⟩ := ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)
      refine ⟨min a z, lt_min (hQ a List.mem_cons_self) hz, ?_⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hzQ q hq)
  obtain ⟨z, hz, hzQ⟩ := hz
  obtain ⟨h, h1, h2, hU, hi⟩ := exists_colour_notMem hc i U y z hz
  exact ⟨h, h1, fun q hq => h2.trans_le (hzQ q hq), hU, hi⟩

/-- A height of a given colour below `x`, above all the heights of the list `P` and outside
the finite set `U`. -/
private theorem exists_below (hc : DenseColours χ) (i : κ) (x : ℝ) (P : List ℝ) (U : Finset ℝ)
    (hP : ∀ p ∈ P, p < x) : ∃ h, h < x ∧ (∀ p ∈ P, p < h) ∧ h ∉ U ∧ χ h = i := by
  have hz : ∃ z, z < x ∧ ∀ p ∈ P, p ≤ z := by
    induction P with
    | nil => exact ⟨x - 1, sub_one_lt x, by simp⟩
    | cons a P ih =>
      obtain ⟨z, hz, hzP⟩ := ih fun p hp => hP p (List.mem_cons_of_mem _ hp)
      refine ⟨max a z, max_lt (hP a List.mem_cons_self) hz, ?_⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact le_max_left _ _
      · exact (hzP p hp).trans (le_max_right _ _)
  obtain ⟨z, hz, hzP⟩ := hz
  obtain ⟨h, h1, h2, hU, hi⟩ := exists_colour_notMem hc i U z x hz
  exact ⟨h, h2, fun p hp => (hzP p hp).trans_lt h1, hU, hi⟩
/-- One crossing read on an increasing list: for an increasing list `L` of rows that carry a
strand, a finite set `U` of heights and a crossing `l` at a position of `L`, there is an event
that leaves a row of `L` and reaches a new row of the same colour outside `U`, whose jump is
the single crossing `l`, and after which the rows that carry a strand form again an increasing
list of the same length. -/
private theorem exists_unit_event (hc : DenseColours χ) (L : List ℝ) (U : Finset ℝ)
    (hL : L.Pairwise (· < ·)) (l : ℕ × Bool) (hl : l.1 + 1 < L.length) :
    ∃ (e : ℝ × ℝ) (L' : List ℝ), L'.Pairwise (· < ·) ∧ L'.length = L.length ∧
      e.1 ∈ L.toFinset ∧ e.2 ∉ L.toFinset ∧ e.2 ∉ U ∧ step L.toFinset e = L'.toFinset ∧
      sym L.toFinset e = unitJump l ∧ χ e.1 = χ e.2 := by
  obtain ⟨i, b⟩ := l
  obtain ⟨L₁, x, y, L₂, rfl, rfl⟩ : ∃ L₁ x y L₂, L = L₁ ++ x :: y :: L₂ ∧ L₁.length = i := by
    have h1 : i < L.length := Nat.lt_of_succ_lt hl
    refine ⟨L.take i, L[i], L[i + 1], L.drop (i + 1 + 1), ?_, ?_⟩
    · rw [← List.drop_eq_getElem_cons hl, ← List.drop_eq_getElem_cons h1, List.take_append_drop]
    · rw [List.length_take]
      exact min_eq_left h1.le
  obtain ⟨hL₁, hyL₂, hL₁x, hxyL₂, hL₁yL₂⟩ := pairwise_lt_insert.1 hL
  obtain ⟨hxy, hL₂⟩ := List.pairwise_cons.1 hyL₂
  have hxy' : x < y := hxyL₂ y List.mem_cons_self
  cases b
  · -- the strand of the row `x` jumps over the row `y`
    obtain ⟨h, hyh, hhL₂, hhU, hχ⟩ := exists_above hc (χ x) y L₂ U hxy
    have hnew : ((L₁ ++ [y]) ++ h :: L₂).Pairwise (· < ·) := by
      rw [pairwise_lt_insert]
      refine ⟨?_, hL₂, ?_, hhL₂, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hL₁, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩
        rw [List.mem_singleton] at hq
        exact hq ▸ hL₁yL₂ p hp y List.mem_cons_self
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact (hL₁yL₂ p hp y List.mem_cons_self).trans hyh
        · rw [List.mem_singleton] at hp
          exact hp ▸ hyh
      · intro p hp q hq
        rcases List.mem_append.1 hp with hp | hp
        · exact hL₁yL₂ p hp q (List.mem_cons_of_mem _ hq)
        · rw [List.mem_singleton] at hp
          exact hp ▸ hxy q hq
    obtain ⟨k1, k2, k3, k4⟩ := step_sorted (P := L₁) (Q := y :: L₂) (P' := L₁ ++ [y]) (Q' := L₂)
      (x := x) (h := h) hL hnew (by simp) (hxy'.trans hyh).ne'
    refine ⟨(x, h), (L₁ ++ [y]) ++ h :: L₂, hnew, by simp, k1, k2, hhU, k3, ?_, hχ.symm⟩
    rw [k4]
    simp [unitJump, hxy'.trans hyh]
  · -- the strand of the row `y` jumps over the row `x`
    obtain ⟨h, hhx, hL₁h, hhU, hχ⟩ := exists_below hc (χ y) x L₁ U hL₁x
    have hold : L₁ ++ x :: y :: L₂ = (L₁ ++ [x]) ++ y :: L₂ := by simp
    have hnew : (L₁ ++ h :: x :: L₂).Pairwise (· < ·) := by
      rw [pairwise_lt_insert]
      refine ⟨hL₁, List.pairwise_cons.2 ⟨?_, hL₂⟩, hL₁h, ?_, ?_⟩
      · exact fun q hq => hxyL₂ q (List.mem_cons_of_mem _ hq)
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hhx
        · exact hhx.trans (hxyL₂ q (List.mem_cons_of_mem _ hq))
      · intro p hp q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hL₁x p hp
        · exact hL₁yL₂ p hp q (List.mem_cons_of_mem _ hq)
    rw [hold] at hL ⊢
    obtain ⟨k1, k2, k3, k4⟩ := step_sorted (P := L₁ ++ [x]) (Q := L₂) (P' := L₁)
      (Q' := x :: L₂) (x := y) (h := h) hL hnew (by simp) (hhx.trans hxy').ne
    refine ⟨(y, h), L₁ ++ h :: x :: L₂, hnew, by simp, k1, k2, hhU, k3, ?_, hχ.symm⟩
    rw [k4]
    simp [unitJump, (hhx.trans hxy').le]

/-- A word of crossings read on an increasing list: for an increasing list `L` of rows that
carry a strand, a finite set `U` of heights and a word `w` of crossings at positions of `L`,
there is a coloured list of events that can be read from `L`, that reaches only new rows,
different from each other and outside `U`, whose jumps are the single crossings of `w`, and
after which the rows that carry a strand form again an increasing list of the same length. -/
private theorem exists_word_events (hc : DenseColours χ) (w : List (ℕ × Bool)) :
    ∀ (L : List ℝ) (U : Finset ℝ), L.Pairwise (· < ·) → (∀ l ∈ w, l.1 + 1 < L.length) →
      ∃ (E : List (ℝ × ℝ)) (L' : List ℝ), L'.Pairwise (· < ·) ∧ L'.length = L.length ∧
        Runs L.toFinset E ∧ after L.toFinset E = L'.toFinset ∧
        jw L.toFinset E = w.map unitJump ∧ (E.map Prod.snd).Nodup ∧
        (∀ h ∈ E.map Prod.snd, h ∉ U) ∧ Coloured χ E := by
  induction w with
  | nil =>
    intro L U hL _
    exact ⟨[], L, hL, rfl, trivial, rfl, rfl, List.nodup_nil, by simp, coloured_nil χ⟩
  | cons l w ih =>
    intro L U hL hw
    obtain ⟨e, L₁, hL₁, hlen₁, he₁, he₂, heU, hstep, hsym, heχ⟩ :=
      exists_unit_event hc L U hL l (hw l List.mem_cons_self)
    obtain ⟨E, L', hL', hlen', hruns, hafter, hjw, hnd, hU, hcol⟩ :=
      ih L₁ (insert e.2 U) hL₁
        (fun l' hl' => by rw [hlen₁]; exact hw l' (List.mem_cons_of_mem _ hl'))
    refine ⟨e :: E, L', hL', hlen'.trans hlen₁, ⟨he₁, he₂, by rw [hstep]; exact hruns⟩,
      ?_, ?_, ?_, ?_, coloured_cons.2 ⟨heχ, hcol⟩⟩
    · rw [after_cons, hstep, hafter]
    · simp only [jw, List.map_cons]
      rw [hsym, hstep, hjw]
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hmem => hU _ hmem (Finset.mem_insert_self _ _), hnd⟩
    · intro h hh
      rw [List.map_cons, List.mem_cons] at hh
      rcases hh with rfl | hh
      · exact heU
      · exact fun hmem => hU h hh (Finset.mem_insert_of_mem hmem)
/-- The values of an increasing sequence at successive numbers form an increasing list. -/
private theorem pairwise_map_range' {f : ℕ → ℝ} (hf : StrictMono f) (a k : ℕ) :
    ((List.range' a k).map f).Pairwise (· < ·) :=
  List.Pairwise.map f (fun _ _ h => hf h) List.pairwise_lt_range'

/-- The first half of the closing events: if the rows that carry a strand are an increasing
list `P` followed by the values of an increasing sequence `f` above `P` at the `k` numbers from
the length of `P` on, then the strands of `P` can jump one after the other, the highest first,
to the values of `f` at the numbers below the length of `P`, without any crossing; the events
join heights of one colour if the entries of `P` have the colours of the values of `f` at their
places. -/
private theorem exists_closing_up {f : ℕ → ℝ} (hf : StrictMono f) (P : List ℝ) :
    ∀ k : ℕ, P.Pairwise (· < ·) → (∀ p ∈ P, ∀ r, p < f r) →
      (∀ r (hr : r < P.length), χ P[r] = χ (f r)) →
      ∃ E : List (ℝ × ℝ),
        Runs (P ++ (List.range' P.length k).map f).toFinset E ∧
        after (P ++ (List.range' P.length k).map f).toFinset E =
          ((List.range' 0 (P.length + k)).map f).toFinset ∧
        jw (P ++ (List.range' P.length k).map f).toFinset E =
          (List.range P.length).reverse.map (fun r => (r, r, true)) ∧
        E.map Prod.snd = (List.range P.length).reverse.map f ∧ Coloured χ E := by
  induction P using List.reverseRecOn with
  | nil =>
    intro k _ _ _
    exact ⟨[], trivial, by simp [after], rfl, rfl, coloured_nil χ⟩
  | append_singleton P x ih =>
    intro k hP hPf hPχ
    have hPχ' : ∀ r (hr : r < P.length), χ P[r] = χ (f r) := fun r hr => by
      have h := hPχ r (by rw [List.length_append]; exact Nat.lt_add_right _ hr)
      rwa [List.getElem_append_left hr] at h
    have hxχ : χ x = χ (f P.length) := by
      have h := hPχ P.length (by simp)
      simpa using h
    have hP' : P.Pairwise (· < ·) := (List.pairwise_append.1 hP).1
    have hPx : ∀ p ∈ P, p < x := fun p hp =>
      (List.pairwise_append.1 hP).2.2 p hp x (List.mem_singleton_self x)
    have hPf' : ∀ p ∈ P, ∀ r, p < f r := fun p hp => hPf p (List.mem_append_left _ hp)
    have hxf : ∀ r, x < f r := hPf x (List.mem_append_right _ (List.mem_singleton_self x))
    obtain ⟨E, hr, ha, hj, hs, hEχ⟩ := ih (k + 1) hP' hPf' hPχ'
    have e1 : (P ++ [x]) ++ (List.range' (P ++ [x]).length k).map f =
        P ++ x :: (List.range' (P.length + 1) k).map f := by simp
    have e2 : P ++ (List.range' P.length (k + 1)).map f =
        P ++ f P.length :: (List.range' (P.length + 1) k).map f := by
      rw [List.range'_succ, List.map_cons]
    have e3 : (List.range (P ++ [x]).length).reverse =
        P.length :: (List.range P.length).reverse := by
      simp [List.range_succ]
    have e4 : (P ++ [x]).length + k = P.length + (k + 1) := by
      rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k]
    have hQ : ((List.range' (P.length + 1) k).map f).Pairwise (· < ·) :=
      pairwise_map_range' hf _ _
    have hfQ : ∀ q ∈ (List.range' (P.length + 1) k).map f, f P.length < q := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact hf (Nat.lt_of_succ_le (List.mem_range'_1.1 hr).1)
    have hPQ : ∀ p ∈ P, ∀ q ∈ (List.range' (P.length + 1) k).map f, p < q := by
      intro p hp q hq
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hq
      exact hPf' p hp r
    have hxQ : ∀ q ∈ (List.range' (P.length + 1) k).map f, x < q := by
      intro q hq
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hq
      exact hxf r
    have hold : (P ++ x :: (List.range' (P.length + 1) k).map f).Pairwise (· < ·) :=
      pairwise_lt_insert.2 ⟨hP', hQ, hPx, hxQ, hPQ⟩
    have hnew : (P ++ f P.length :: (List.range' (P.length + 1) k).map f).Pairwise (· < ·) :=
      pairwise_lt_insert.2 ⟨hP', hQ, fun p hp => hPf' p hp _, hfQ, hPQ⟩
    obtain ⟨k1, k2, k3, k4⟩ := step_sorted hold hnew rfl (hxf P.length).ne'
    rw [e2] at hr ha hj
    rw [e1, e3, e4]
    refine ⟨(x, f P.length) :: E, ⟨k1, k2, by rw [k3]; exact hr⟩, ?_, ?_, ?_,
      coloured_cons.2 ⟨hxχ, hEχ⟩⟩
    · rw [after_cons, k3, ha]
    · simp only [jw, List.map_cons]
      rw [k4, k3, hj]
      simp [hxf P.length]
    · rw [List.map_cons, List.map_cons, hs]

/-- The second half of the closing events: if the rows that carry a strand are the values of
an increasing sequence `g` at the numbers below `n` followed by the values of an increasing
sequence `f` at the `k` numbers from `n` on, and the values of `g` at the numbers below `n + k`
lie below the values of `f`, then the strands at the values of `f` can jump one after the
other, the lowest first, to the values of `g` at the same numbers, without any crossing; the
events join heights of one colour if the values of `f` and `g` at every number have the same
colour. -/
private theorem exists_closing_down {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (N : ℕ) (hgf : ∀ r r', r < N → g r < f r') (hχ : ∀ r, χ (f r) = χ (g r)) :
    ∀ k n : ℕ, n + k ≤ N → ∃ E : List (ℝ × ℝ),
      Runs ((List.range n).map g ++ (List.range' n k).map f).toFinset E ∧
      after ((List.range n).map g ++ (List.range' n k).map f).toFinset E =
        ((List.range (n + k)).map g).toFinset ∧
      jw ((List.range n).map g ++ (List.range' n k).map f).toFinset E =
        (List.range' n k).map (fun r => (r, r, false)) ∧
      E.map Prod.fst = (List.range' n k).map f ∧ E.map Prod.snd = (List.range' n k).map g ∧
      Coloured χ E := by
  intro k
  induction k with
  | zero =>
    intro n _
    exact ⟨[], trivial, by simp [after], rfl, rfl, rfl, coloured_nil χ⟩
  | succ k ih =>
    intro n hn
    have e3 : n + 1 + k = n + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    have hnN : n < N := by omega
    obtain ⟨E, hr, ha, hj, h1, h2, hEχ⟩ := ih (n + 1) (by rw [e3]; exact hn)
    have e1 : (List.range n).map g ++ (List.range' n (k + 1)).map f =
        (List.range n).map g ++ f n :: (List.range' (n + 1) k).map f := by
      rw [List.range'_succ, List.map_cons]
    have e2 : (List.range (n + 1)).map g ++ (List.range' (n + 1) k).map f =
        (List.range n).map g ++ g n :: (List.range' (n + 1) k).map f := by
      simp [List.range_succ]
    have hP : ((List.range n).map g).Pairwise (· < ·) := by
      rw [List.range_eq_range']
      exact pairwise_map_range' hg _ _
    have hQ : ((List.range' (n + 1) k).map f).Pairwise (· < ·) := pairwise_map_range' hf _ _
    have hPQ : ∀ p ∈ (List.range n).map g, ∀ q ∈ (List.range' (n + 1) k).map f, p < q := by
      intro p hp q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      obtain ⟨r', -, rfl⟩ := List.mem_map.1 hq
      exact hgf r r' ((List.mem_range.1 hr).trans hnN)
    have hPf : ∀ p ∈ (List.range n).map g, p < f n := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact hgf r n ((List.mem_range.1 hr).trans hnN)
    have hPg : ∀ p ∈ (List.range n).map g, p < g n := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact hg (List.mem_range.1 hr)
    have hfQ : ∀ q ∈ (List.range' (n + 1) k).map f, f n < q := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact hf (Nat.lt_of_succ_le (List.mem_range'_1.1 hr).1)
    have hgQ : ∀ q ∈ (List.range' (n + 1) k).map f, g n < q := by
      intro q hq
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hq
      exact hgf n r hnN
    have hold : ((List.range n).map g ++ f n :: (List.range' (n + 1) k).map f).Pairwise
        (· < ·) := pairwise_lt_insert.2 ⟨hP, hQ, hPf, hfQ, hPQ⟩
    have hnew : ((List.range n).map g ++ g n :: (List.range' (n + 1) k).map f).Pairwise
        (· < ·) := pairwise_lt_insert.2 ⟨hP, hQ, hPg, hgQ, hPQ⟩
    obtain ⟨k1, k2, k3, k4⟩ := step_sorted hold hnew rfl (hgf n n hnN).ne
    rw [e2] at hr ha hj
    rw [e3] at ha
    rw [e1]
    refine ⟨(f n, g n) :: E, ⟨k1, k2, by rw [k3]; exact hr⟩, ?_, ?_, ?_, ?_,
      coloured_cons.2 ⟨hχ n, hEχ⟩⟩
    · rw [after_cons, k3, ha]
    · simp only [jw]
      rw [k4, k3, hj, List.range'_succ, List.map_cons]
      simp [(hgf n n hnN).le]
    · rw [List.map_cons, h1, List.range'_succ, List.map_cons]
    · rw [List.map_cons, h2, List.range'_succ, List.map_cons]

/-- The two heights of an event of a list that can be read are different. -/
private theorem fst_ne_snd_of_runs {E : List (ℝ × ℝ)} :
    ∀ {A : Finset ℝ}, Runs A E → ∀ e ∈ E, e.1 ≠ e.2 := by
  induction E with
  | nil => intro A _ e he; exact absurd he List.not_mem_nil
  | cons e₀ E ih =>
    intro A hr e he
    obtain ⟨h1, h2, h3⟩ := hr
    rcases List.mem_cons.1 he with rfl | he
    · exact fun h => h2 (h ▸ h1)
    · exact ih h3 e he

/-- A list of events that can be read from the set `A` and that reaches only new rows,
different from each other and outside `A`, leaves no row twice; the rows that it leaves and the
rows that carry a strand after it are together the rows of `A` and the rows that it reaches;
and no row that it leaves carries a strand after it. -/
private theorem nodup_fst_of_runs {E : List (ℝ × ℝ)} :
    ∀ {A : Finset ℝ}, Runs A E → (E.map Prod.snd).Nodup → (∀ h ∈ E.map Prod.snd, h ∉ A) →
      (E.map Prod.fst).Nodup ∧
      (∀ y, y ∈ E.map Prod.fst ∨ y ∈ after A E ↔ y ∈ A ∨ y ∈ E.map Prod.snd) ∧
      ∀ y ∈ E.map Prod.fst, y ∉ after A E := by
  induction E with
  | nil =>
    intro A _ _ _
    exact ⟨List.nodup_nil, fun y => by simp [after], fun y hy => absurd hy List.not_mem_nil⟩
  | cons e E ih =>
    intro A hr hnd hA
    obtain ⟨h1, h2, h3⟩ := hr
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : e.1 ≠ e.2 := fun h => h2 (h ▸ h1)
    have hA' : ∀ h ∈ E.map Prod.snd, h ∉ step A e := by
      intro h hh hmem
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      · exact hnd.1 hh
      · exact hA h (List.mem_cons_of_mem _ hh) (Finset.mem_of_mem_erase hmem)
    obtain ⟨i1, i2, i3⟩ := ih h3 hnd.2 hA'
    have hstep : ∀ y, y ∈ step A e ↔ y = e.2 ∨ (y ≠ e.1 ∧ y ∈ A) := fun y => by
      unfold step
      rw [Finset.mem_insert, Finset.mem_erase]
    have he1 : e.1 ∉ E.map Prod.fst ∧ e.1 ∉ after (step A e) E := by
      have h := (i2 e.1).not.2 (by
        rw [hstep]
        rintro ((h | h) | h)
        · exact hne h
        · exact h.1 rfl
        · exact hA e.1 (List.mem_cons_of_mem _ h) h1)
      exact not_or.1 h
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨he1.1, i1⟩
    · intro y
      rw [after_cons, List.map_cons, List.map_cons, List.mem_cons, List.mem_cons, or_assoc, i2,
        hstep]
      constructor
      · rintro (h | (h | h) | h)
        · exact Or.inl (h ▸ h1)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h.2
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · by_cases hy : y = e.1
          · exact Or.inl hy
          · exact Or.inr (Or.inl (Or.inr ⟨hy, h⟩))
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr h)
    · intro y hy
      rw [after_cons]
      rw [List.map_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact he1.2
      · exact i3 y hy

/-- For every word `w` of crossings on `s` strands and every list `L` of `s` colours that the
crossings of `w` return to itself there is a valid coloured list of real events with `s`
strands of the colours `L`, from the lowest to the highest, whose list of jumps is the list of
the crossings of `w` followed by the jumps without crossings of `closing s`. -/
theorem exists_valid_jw {l : ℕ} {χ : ℝ → Fin l} (hc : DenseColours χ) (s : ℕ)
    (w : List (ℕ × Bool)) (hw : ∀ l ∈ w, l.1 + 1 < s) (L : List (Fin l)) (hL : L.length = s)
    (hinv : labelsAfter L (w.map unitJump) = L) :
    ∃ E : List (ℝ × ℝ), Valid E ∧ strands E = s ∧ Coloured χ E ∧ labels χ (init E) = L ∧
      jw (init E) E = w.map unitJump ++ closing s := by
  -- a colour for every number: the colours of `L` at the numbers below `s`
  obtain ⟨col, hcol⟩ : ∃ col : ℕ → Fin l, ∀ r (hr : r < L.length), col r = L[r] :=
    ⟨fun r => L.getD r (χ 0), fun r hr => by
      change L.getD r (χ 0) = L[r]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]⟩
  -- increasing rows of these colours carry the strands at the beginning
  obtain ⟨g, hg, -, hgχ⟩ := exists_strictMono_colour hc col 0
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : List ℝ, L₀ = (List.range s).map g := ⟨_, rfl⟩
  have hL₀s : L₀.Pairwise (· < ·) := by
    rw [hL₀, List.range_eq_range']
    exact pairwise_map_range' hg _ _
  have hL₀len : L₀.length = s := by rw [hL₀, List.length_map, List.length_range]
  have hL₀χ : L₀.map χ = L := by
    refine List.ext_getElem (by rw [List.length_map, hL₀len, hL]) fun r h1 h2 => ?_
    simp only [hL₀, List.getElem_map, List.getElem_range]
    rw [hgχ, hcol r h2]
  have hlab₀ : labels χ L₀.toFinset = L := by rw [labels_toFinset hL₀s, hL₀χ]
  -- the events of the word
  obtain ⟨Ew, L', hLs, hLlen, hrw, haw, hjw, hndw, hUw, hχw⟩ :=
    exists_word_events hc w L₀ L₀.toFinset hL₀s (fun l hl => by rw [hL₀len]; exact hw l hl)
  rw [hL₀len] at hLlen
  -- the crossings of the word return the colours of the strands to themselves
  have hL'χ : L'.map χ = L := by
    have h1 := hrw.labels_after hχw
    rwa [haw, hjw, hlab₀, hinv, labels_toFinset hLs] at h1
  -- a height above all the heights used so far
  obtain ⟨M₀, hM₀⟩ := Finset.exists_le (L'.toFinset ∪ (Ew.map Prod.snd).toFinset ∪ L₀.toFinset)
  have hML : ∀ p ∈ L', p ≤ M₀ := fun p hp => hM₀ p (by simp [hp])
  have hMw : ∀ p ∈ Ew.map Prod.snd, p ≤ M₀ := fun p hp =>
    hM₀ p (by simp only [Finset.mem_union, List.mem_toFinset]; exact Or.inl (Or.inr hp))
  have hM₀' : ∀ p ∈ L₀, p ≤ M₀ := fun p hp => hM₀ p (by simp [hp])
  obtain ⟨f, hf, hfM, hfχ⟩ := exists_strictMono_colour hc col M₀
  -- the closing events
  obtain ⟨E₁, hr₁, ha₁, hj₁, hs₁, hχ₁⟩ := exists_closing_up (χ := χ) hf L' 0 hLs
    (fun p hp r => (hML p hp).trans_lt (hfM r))
    (fun r hr => by
      have hr' : r < L.length := by rw [hL, ← hLlen]; exact hr
      have h1 : (L'.map χ)[r]'(by rw [List.length_map]; exact hr) = L[r] :=
        List.getElem_of_eq hL'χ _
      rw [List.getElem_map] at h1
      rw [h1, hfχ, hcol r hr'])
  have hgf : ∀ r r' : ℕ, r < s → g r < f r' := fun r r' hr =>
    (hM₀' (g r) (by rw [hL₀]; exact List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)).trans_lt
      (hfM r')
  obtain ⟨E₂, hr₂, ha₂, hj₂, hf₂, hs₂, hχ₂⟩ :=
    exists_closing_down (χ := χ) hf hg s hgf (fun r => by rw [hfχ, hgχ]) s 0
      (Nat.zero_add s).le
  simp only [List.range'_zero, List.map_nil, List.append_nil, Nat.add_zero, hLlen]
    at hr₁ ha₁ hj₁ hs₁
  simp only [List.range_zero, List.map_nil, List.nil_append, Nat.zero_add,
    ← List.range_eq_range'] at hr₂ ha₂ hj₂ hf₂ hs₂
  rw [← hL₀] at ha₂ hs₂
  rw [← List.range_eq_range'] at ha₁
  obtain ⟨T, hT⟩ : ∃ T : List ℝ, T = (List.range s).map f := ⟨_, rfl⟩
  rw [← hT] at ha₁ hr₂ ha₂ hj₂ hf₂
  have hTnd : T.Nodup := by
    rw [hT]
    exact List.nodup_range.map hf.injective
  -- the events of the word followed by the first half of the closing events
  have hr₁' : Runs L₀.toFinset (Ew ++ E₁) := runs_append.2 ⟨hrw, by rw [haw]; exact hr₁⟩
  have ha₁' : after L₀.toFinset (Ew ++ E₁) = T.toFinset := by rw [after_append, haw, ha₁]
  have hs₁' : ∀ q ∈ E₁.map Prod.snd, M₀ < q := by
    intro q hq
    rw [hs₁] at hq
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hq
    exact hfM r
  have hnd₁ : ((Ew ++ E₁).map Prod.snd).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hndw, ?_, fun a ha b hb hab => ?_⟩
    · rw [hs₁]
      exact (List.nodup_reverse.2 List.nodup_range).map hf.injective
    · exact absurd (hMw a ha) (hab ▸ hs₁' b hb).not_ge
  have hfresh : ∀ h ∈ (Ew ++ E₁).map Prod.snd, h ∉ L₀.toFinset := by
    intro h hh
    rw [List.map_append, List.mem_append] at hh
    rcases hh with hh | hh
    · exact hUw h hh
    · exact fun hmem => absurd (hM₀' h (List.mem_toFinset.1 hmem)) (hs₁' h hh).not_ge
  obtain ⟨n1, n2, n3⟩ := nodup_fst_of_runs hr₁' hnd₁ hfresh
  rw [ha₁'] at n2 n3
  -- the whole list
  have hruns : Runs L₀.toFinset ((Ew ++ E₁) ++ E₂) :=
    runs_append.2 ⟨hr₁', by rw [ha₁']; exact hr₂⟩
  have hmem : ∀ y, y ∈ ((Ew ++ E₁) ++ E₂).map Prod.fst ↔
      y ∈ ((Ew ++ E₁) ++ E₂).map Prod.snd := by
    intro y
    rw [List.map_append (l₁ := Ew ++ E₁), List.map_append (l₁ := Ew ++ E₁), List.mem_append,
      List.mem_append, hf₂, hs₂, ← List.mem_toFinset (l := T), n2 y, List.mem_toFinset, or_comm]
  have hv : Valid ((Ew ++ E₁) ++ E₂) := by
    refine ⟨?_, ?_, hmem, fst_ne_snd_of_runs hruns⟩
    · rw [List.map_append, List.nodup_append, hf₂]
      exact ⟨n1, hTnd, fun a ha b hb hab => n3 a ha (List.mem_toFinset.2 (hab ▸ hb))⟩
    · rw [List.map_append, List.nodup_append, hs₂]
      exact ⟨hnd₁, hL₀s.nodup, fun a ha b hb hab =>
        hfresh a ha (List.mem_toFinset.2 (hab ▸ hb))⟩
  have hinit : init ((Ew ++ E₁) ++ E₂) = L₀.toFinset :=
    hv.init_eq_of_runs hruns fun y hy => by
      rw [hmem, List.map_append, List.mem_append, hs₂]
      exact Or.inr (List.mem_toFinset.1 hy)
  refine ⟨(Ew ++ E₁) ++ E₂, hv, ?_,
    coloured_append.2 ⟨coloured_append.2 ⟨hχw, hχ₁⟩, hχ₂⟩, ?_, ?_⟩
  · unfold strands
    rw [hinit, List.toFinset_card_of_nodup hL₀s.nodup, hL₀len]
  · rw [hinit, hlab₀]
  · rw [hinit, jw_append, jw_append, ha₁', haw, hjw, hj₁, hj₂, List.append_assoc]
    rfl

/-- The braid word of the list of jumps of a word followed by jumps without crossings is the
word. -/
theorem wordOf_map_unitJump_append_closing (s : ℕ) (w : List (ℕ × Bool)) :
    wordOf (w.map unitJump ++ closing s) = w := by
  have h1 : ∀ l : ℕ × Bool, letters (unitJump l).1 (unitJump l).2.1 = [l] := by
    rintro ⟨i, b⟩
    cases b
    · simp [unitJump, letters]
    · simp [unitJump, letters]
  have h2 : wordOf (closing s) = [] := by
    simp [wordOf, closing, letters]
  have h3 : wordOf (w.map unitJump) = w := by
    induction w with
    | nil => rfl
    | cons l w ih =>
      simp only [wordOf, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [ih, h1]
      rfl
  have h4 : wordOf (w.map unitJump ++ closing s) =
      wordOf (w.map unitJump) ++ wordOf (closing s) := List.flatMap_append
  rw [h4, h2, h3, List.append_nil]

end Events

end Grid
