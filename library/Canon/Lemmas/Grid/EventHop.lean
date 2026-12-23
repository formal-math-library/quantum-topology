/-
Insertion of a jump without crossing at any place of a valid list of events.
-/
import Canon.Lemmas.Grid.EventRotate
import Mathlib.Tactic.Linarith

/-!
# Insertion of a jump without crossing

At any place of a valid coloured list of real events, any strand may be made to jump to a new
row of its colour that is a neighbour of its row, above or below: the event that leaves the row
is split at the new height, and the first half is moved by commutations to the chosen place.
The list of jumps gains one jump without crossing and is otherwise unchanged, and so are the
colours of the strands.
-/

namespace Grid

namespace Events

section LinearOrder

variable {H : Type*} [LinearOrder H]

/-- Every number below the number of the rows of `A` is the rank of a row of `A`. -/
theorem exists_rank_eq (A : Finset H) {p : ℕ} (hp : p < A.card) : ∃ y ∈ A, rank A y = p := by
  have hsub : A.image (rank A) ⊆ Finset.range A.card := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hr
    rw [Finset.mem_range]
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hy
    simp at this
  have hcard : (A.image (rank A)).card = A.card :=
    Finset.card_image_of_injOn fun y hy z hz h => eq_of_rank_eq hy hz h
  have heq : A.image (rank A) = Finset.range A.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have hmem : p ∈ A.image (rank A) := by
    rw [heq]
    exact Finset.mem_range.2 hp
  obtain ⟨y, hy, h⟩ := Finset.mem_image.1 hmem
  exact ⟨y, hy, h⟩

/-- Replacing the row `y` of a set of rows by a height `y'` that lies on the same side of `a`
does not change the rank of `a`. -/
theorem rank_replace {B : Finset H} {y y' a : H} (hy : y ∈ B) (hy' : y' ∉ B)
    (h : y < a ↔ y' < a) : rank (insert y' (B.erase y)) a = rank B a := by
  rw [rank_insert (fun hm => hy' (Finset.mem_of_mem_erase hm)), rank_erase hy a]
  by_cases hc : y < a
  · simp [hc, h.1 hc]
  · have hc' : ¬ y' < a := fun h' => hc (h.2 h')
    simp [hc, hc']

/-- Replacing the row `y` by the height `y'` and then reading an event that touches neither is
reading the event and then replacing. -/
theorem step_replace {B : Finset H} {y y' : H} {e : H × H} (h1 : e.1 ≠ y') (h2 : e.2 ≠ y) :
    step (insert y' (B.erase y)) e = insert y' ((step B e).erase y) := by
  ext z
  simp only [step, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (hz | ⟨hz1, hz | ⟨hz2, hz3⟩⟩)
    · exact Or.inr ⟨hz ▸ h2, Or.inl hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hz2, Or.inr ⟨hz1, hz3⟩⟩
  · rintro (hz | ⟨hz1, hz | ⟨hz2, hz3⟩⟩)
    · exact Or.inr ⟨hz ▸ fun h => h1 h.symm, Or.inl hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hz2, Or.inr ⟨hz1, hz3⟩⟩

/-- Replacing the row `y` by the height `y'` and then removing another row is removing the row
and then replacing. -/
theorem erase_replace {B : Finset H} {y y' a : H} (h1 : a ≠ y') :
    (insert y' (B.erase y)).erase a = insert y' ((B.erase a).erase y) := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨hz1, hz | ⟨hz2, hz3⟩⟩
    · exact Or.inl hz
    · exact Or.inr ⟨hz2, hz1, hz3⟩
  · rintro (hz | ⟨hz2, hz1, hz3⟩)
    · exact ⟨hz ▸ fun h => h1 h.symm, Or.inl hz⟩
    · exact ⟨hz1, Or.inr ⟨hz2, hz3⟩⟩

/-- Replacing the row `y` by a height `y'` on the same side of the two heights of an event does
not change the jump of the event. -/
theorem sym_replace {B : Finset H} {y y' : H} {e : H × H} (hy : y ∈ B) (hy' : y' ∉ B)
    (h1 : e.1 ≠ y) (h1' : e.1 ≠ y') (ha : y < e.1 ↔ y' < e.1) (hb : y < e.2 ↔ y' < e.2) :
    sym (insert y' (B.erase y)) e = sym B e := by
  have hr1 := rank_replace hy hy' ha
  have hr2 : rank ((insert y' (B.erase y)).erase e.1) e.2 = rank (B.erase e.1) e.2 := by
    rw [erase_replace h1']
    exact rank_replace (Finset.mem_erase.2 ⟨h1.symm, hy⟩)
      (fun hm => hy' (Finset.mem_of_mem_erase hm)) hb
  show (rank (insert y' (B.erase y)) e.1, rank ((insert y' (B.erase y)).erase e.1) e.2,
    decide (e.1 < e.2)) = (rank B e.1, rank (B.erase e.1) e.2, decide (e.1 < e.2))
  rw [hr1, hr2]

/-- Along a list of events that do not touch the row `y` nor the height `y'`, and whose heights
lie on the same side of both, replacing `y` by `y'` in the set of the rows that carry a strand
changes neither the jumps nor the possibility of reading the list, and the replacement persists
to the end. -/
theorem replace_along {y y' : H} : ∀ (L : List (H × H)) (B : Finset H), y ∈ B → y' ∉ B →
    (∀ e ∈ L, e.1 ≠ y ∧ e.2 ≠ y ∧ e.1 ≠ y' ∧ e.2 ≠ y' ∧ (y < e.1 ↔ y' < e.1) ∧
      (y < e.2 ↔ y' < e.2)) →
    after (insert y' (B.erase y)) L = insert y' ((after B L).erase y) ∧
      jw (insert y' (B.erase y)) L = jw B L ∧ (Runs B L → Runs (insert y' (B.erase y)) L) ∧
      y ∈ after B L ∧ y' ∉ after B L
  | [], _, hy, hy', _ => ⟨rfl, rfl, fun _ => trivial, hy, hy'⟩
  | e :: L, B, hy, hy', h => by
    obtain ⟨h1, h2, h1', h2', ha, hb⟩ := h e List.mem_cons_self
    have hyS : y ∈ step B e :=
      Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h1.symm, hy⟩)
    have hy'S : y' ∉ step B e := by
      simp only [step, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨h2'.symm, fun _ => hy'⟩
    obtain ⟨i1, i2, i3, i4, i5⟩ := replace_along L (step B e) hyS hy'S
      fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨?_, ?_, ?_, i4, i5⟩
    · rw [after_cons, after_cons, step_replace h1' h2, i1]
    · simp only [jw]
      rw [sym_replace hy hy' h1 h1' ha hb, step_replace h1' h2, i2]
    · rintro ⟨r1, r2, r3⟩
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h1, r1⟩), ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨h2', fun _ => r2⟩
      · rw [step_replace h1' h2]
        exact i3 r3

/-- While a list of events is read, a row that carries a strand and is not left is not
reached. -/
theorem Runs.snd_ne_of_fst_ne {y : H} : ∀ (L : List (H × H)) (B : Finset H), Runs B L → y ∈ B →
    (∀ e ∈ L, e.1 ≠ y) → ∀ e ∈ L, e.2 ≠ y
  | [], _, _, _, _ => fun e he => absurd he List.not_mem_nil
  | e :: L, B, hr, hy, h => by
    obtain ⟨-, r2, r3⟩ := hr
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact fun h' => r2 (h' ▸ hy)
    · have h1 := h e List.mem_cons_self
      exact Runs.snd_ne_of_fst_ne L (step B e) r3
        (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h1.symm, hy⟩))
        (fun e'' he'' => h e'' (List.mem_cons_of_mem _ he'')) e' he'

/-- A row that carries a strand after a list of events carried one before or is reached by an
event of the list. -/
theorem mem_or_mem_of_mem_after : ∀ (L : List (H × H)) (B : Finset H) (z : H),
    z ∈ after B L → z ∈ B ∨ z ∈ L.map Prod.snd
  | [], _, _, h => Or.inl h
  | e :: L, B, z, h => by
    rw [after_cons] at h
    rcases mem_or_mem_of_mem_after L (step B e) z h with h' | h'
    · simp only [step, Finset.mem_insert, Finset.mem_erase] at h'
      rcases h' with h' | ⟨-, h'⟩
      · exact Or.inr (by simp [h'])
      · exact Or.inl h'
    · exact Or.inr (by simp [h'])

/-- An event none of whose heights lies between two heights, or is one of them, is not
interleaved with the event between these two heights. -/
theorem apart_of_forall_iff {e : H × H} {x y' : H} (n1 : e.1 ≠ x) (n2 : e.2 ≠ x)
    (a1 : e.1 < x ↔ e.1 < y') (a2 : e.2 < x ↔ e.2 < y') (a3 : x < e.1 ↔ y' < e.1)
    (a4 : x < e.2 ↔ y' < e.2) : Apart e (x, y') := by
  simp only [Apart, max_lt_iff, lt_min_iff, min_lt_iff, lt_max_iff]
  rcases lt_or_gt_of_ne n1 with c1 | c1 <;> rcases lt_or_gt_of_ne n2 with c2 | c2
  · exact Or.inl ⟨⟨c1, c2⟩, a1.1 c1, a2.1 c2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨⟨Or.inl c1, Or.inl (a1.1 c1)⟩, Or.inr ⟨c2, a4.1 c2⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨Or.inr c2, Or.inr (a2.1 c2)⟩, Or.inl ⟨c1, a3.1 c1⟩⟩))
  · exact Or.inr (Or.inl ⟨⟨c1, a3.1 c1⟩, c2, a4.1 c2⟩)

end LinearOrder

variable {l : ℕ} {χ : ℝ → Fin l}

/-- Above a real number there is a real number of any given colour below all the greater
elements of a finite set. -/
theorem exists_gt_forall_lt (hc : DenseColours χ) (i : Fin l) (S : Finset ℝ) (y : ℝ) :
    ∃ y', χ y' = i ∧ y < y' ∧ ∀ z ∈ S, y < z → y' < z := by
  have key : ∃ y₀, y < y₀ ∧ ∀ z ∈ S, y < z → y₀ < z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨y + 1, by linarith, by simp⟩
    | insert a S _ ih =>
      obtain ⟨y₀, h0, h1⟩ := ih
      by_cases ha : y < a
      · refine ⟨min y₀ ((y + a) / 2), lt_min h0 (by linarith), fun z hz hyz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact (min_le_right _ _).trans_lt (by linarith)
        · exact (min_le_left _ _).trans_lt (h1 z hz hyz)
      · refine ⟨y₀, h0, fun z hz hyz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact absurd hyz ha
        · exact h1 z hz hyz
  obtain ⟨y₀, h0, h1⟩ := key
  obtain ⟨y', hy1, hy2, hy3⟩ := hc i y y₀ h0
  exact ⟨y', hy3, hy1, fun z hz hyz => hy2.trans (h1 z hz hyz)⟩

/-- Below a real number there is a real number of any given colour above all the smaller
elements of a finite set. -/
theorem exists_lt_forall_gt (hc : DenseColours χ) (i : Fin l) (S : Finset ℝ) (y : ℝ) :
    ∃ y', χ y' = i ∧ y' < y ∧ ∀ z ∈ S, z < y → z < y' := by
  have key : ∃ y₀, y₀ < y ∧ ∀ z ∈ S, z < y → z < y₀ := by
    induction S using Finset.induction_on with
    | empty => exact ⟨y - 1, by linarith, by simp⟩
    | insert a S _ ih =>
      obtain ⟨y₀, h0, h1⟩ := ih
      by_cases ha : a < y
      · refine ⟨max y₀ ((y + a) / 2), max_lt h0 (by linarith), fun z hz hyz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
        · exact (h1 z hz hyz).trans_le (le_max_left _ _)
      · refine ⟨y₀, h0, fun z hz hyz => ?_⟩
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact absurd hyz ha
        · exact h1 z hz hyz
  obtain ⟨y₀, h0, h1⟩ := key
  obtain ⟨y', hy1, hy2, hy3⟩ := hc i y₀ y h0
  exact ⟨y', hy3, hy2, fun z hz hyz => (h1 z hz hyz).trans hy1⟩

/-- Next to a real number `y`, above it or below it, there is a new height of any given
colour: no element of the finite set `S` other than `y` lies between the two. -/
theorem exists_neighbour (hc : DenseColours χ) (i : Fin l) (S : Finset ℝ) (y : ℝ) (b : Bool) :
    ∃ y', χ y' = i ∧ y' ∉ S ∧ (y < y' ↔ b = true) ∧ ∀ z ∈ S, z ≠ y → (z < y ↔ z < y') := by
  cases b with
  | true =>
    obtain ⟨y', hi, h0, h1⟩ := exists_gt_forall_lt hc i S y
    refine ⟨y', hi, fun h => lt_irrefl _ (h1 y' h h0), by simp [h0], fun z hz hne => ?_⟩
    refine ⟨fun h => h.trans h0, fun h => ?_⟩
    by_contra hc
    exact lt_asymm h (h1 z hz (lt_of_le_of_ne (not_lt.1 hc) hne.symm))
  | false =>
    obtain ⟨y', hi, h0, h1⟩ := exists_lt_forall_gt hc i S y
    refine ⟨y', hi, fun h => lt_irrefl _ (h1 y' h h0), by simp [h0.le], fun z hz _ => ?_⟩
    exact ⟨fun h => h1 z hz h, fun h => h.trans h0⟩

/-- An event that is not interleaved with any of the events of a block standing before it may
be moved to the front of the block. -/
theorem moveEquiv_move_front {f : ℝ × ℝ} : ∀ (M P R : List (ℝ × ℝ)),
    Valid (P ++ M ++ f :: R) → (∀ e ∈ M, Apart e f) →
      MoveEquiv χ (P ++ M ++ f :: R) (P ++ f :: M ++ R)
  | [], P, R, _, _ => by
    simpa using MoveEquiv.refl (χ := χ) (P ++ f :: R)
  | e :: M, P, R, hv, h => by
    have e1 : P ++ e :: M ++ f :: R = (P ++ [e]) ++ M ++ f :: R := by simp
    have e2 : (P ++ [e]) ++ f :: M ++ R = P ++ e :: f :: (M ++ R) := by simp
    have e3 : P ++ f :: (e :: M) ++ R = P ++ f :: e :: (M ++ R) := by simp
    have h1 := moveEquiv_move_front M (P ++ [e]) R (e1 ▸ hv)
      fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have hv2 : Valid (P ++ e :: f :: (M ++ R)) := by
      refine hv.perm ?_
      have hp : (M ++ f :: R).Perm (f :: (M ++ R)) := List.perm_middle
      simpa using (hp.cons e).append_left P
    have h2 := moveEquiv_swap (χ := χ) hv2 (h e List.mem_cons_self)
    rw [e1, e3]
    rw [e2] at h1
    exact MoveEquiv.trans hv2 h1 h2

/-- A jump without crossing of the strand of rank `p`, upwards or downwards as `b` says, may be
inserted at the front of a valid coloured list of real events; the colours of the strands do
not change. -/
theorem exists_insert_hop_front (hc : DenseColours χ) {E : List (ℝ × ℝ)} (hv : Valid E)
    (hcol : Coloured χ E) {p : ℕ} (hp : p < strands E) (b : Bool) :
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labels χ (init E) ∧
      jw (init E') E' = (p, p, b) :: jw (init E) E := by
  obtain ⟨y, hyA, hrank⟩ := exists_rank_eq (init E) hp
  have hAsub : ∀ z ∈ init E, z ∈ E.map Prod.fst := fun z hz =>
    List.mem_toFinset.1 (Finset.mem_filter.1 hz).1
  obtain ⟨e, he, hey⟩ := List.mem_map.1 (hAsub y hyA)
  obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.1 he
  obtain ⟨x, o⟩ := e
  simp only at hey
  subst hey
  -- the new height
  obtain ⟨y', hχy', hy'S, hyb, hadj⟩ :=
    exists_neighbour hc (χ x) ((L₁ ++ (x, o) :: L₂).map Prod.fst).toFinset x b
  rw [List.mem_toFinset] at hy'S
  have hadj1 : ∀ z ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst, z ≠ x → (z < x ↔ z < y') :=
    fun z hz hne => hadj z (List.mem_toFinset.2 hz) hne
  have hadj2 : ∀ z ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst, z ≠ x → (x < z ↔ y' < z) := by
    intro z hz hne
    have hzy' : z ≠ y' := fun h => hy'S (h ▸ hz)
    constructor
    · intro h
      by_contra hc
      exact lt_asymm h ((hadj1 z hz hne).2 (lt_of_le_of_ne (not_lt.1 hc) hzy'))
    · intro h
      by_contra hc
      exact lt_asymm h ((hadj1 z hz hne).1 (lt_of_le_of_ne (not_lt.1 hc) hne))
  have hsnd : ∀ z, z ∈ (L₁ ++ (x, o) :: L₂).map Prod.snd →
      z ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst := fun z hz => (hv.2.2.1 z).2 hz
  -- the events before the one that leaves the row
  have hnd := hv.1
  simp only [List.map_append, List.map_cons] at hnd
  have hx1 : x ∉ L₁.map Prod.fst := fun h =>
    (List.nodup_append.1 hnd).2.2 x h x List.mem_cons_self rfl
  have hruns := hv.runs_init
  rw [runs_append] at hruns
  obtain ⟨hr1, hxB, hoB, hr2⟩ := hruns
  have hfst1 : ∀ e ∈ L₁, e.1 ≠ x := fun e he h => hx1 (h ▸ List.mem_map.2 ⟨e, he, rfl⟩)
  have hsnd1 := Runs.snd_ne_of_fst_ne L₁ _ hr1 hyA hfst1
  have hmem1 : ∀ e ∈ L₁, e.1 ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst ∧
      e.2 ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst := fun e he =>
    ⟨List.mem_map.2 ⟨e, by simp [he], rfl⟩, hsnd _ (List.mem_map.2 ⟨e, by simp [he], rfl⟩)⟩
  have hox : o ≠ x := fun h => hv.2.2.2 (x, o) (by simp) h.symm
  have hof : o ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst := hsnd _ (by simp)
  have hoy' : o ≠ y' := fun h => hy'S (h ▸ hof)
  have hy'A : y' ∉ init (L₁ ++ (x, o) :: L₂) := fun h => hy'S (hAsub _ h)
  -- the two new lists
  have hv₁ : Valid (L₁ ++ (x, y') :: (y', o) :: L₂) := hv.split_fwd hy'S
  have hv' : Valid ((x, y') :: (L₁ ++ (y', o) :: L₂)) := hv₁.perm List.perm_middle
  have hm1 : MoveEquiv χ (L₁ ++ (x, o) :: L₂) (L₁ ++ (x, y') :: (y', o) :: L₂) :=
    moveEquiv_split_fwd hv hcol hy'S hχy'
  have hm2 : MoveEquiv χ (L₁ ++ (x, y') :: (y', o) :: L₂)
      ((x, y') :: (L₁ ++ (y', o) :: L₂)) := by
    have h := moveEquiv_move_front (χ := χ) (f := (x, y')) L₁ [] ((y', o) :: L₂)
      (by simpa using hv₁)
      (fun e he => apart_of_forall_iff (hfst1 e he) (hsnd1 e he)
        (hadj1 _ (hmem1 e he).1 (hfst1 e he)) (hadj1 _ (hmem1 e he).2 (hsnd1 e he))
        (hadj2 _ (hmem1 e he).1 (hfst1 e he)) (hadj2 _ (hmem1 e he).2 (hsnd1 e he)))
    simpa using h
  -- the rows that carry a strand along the new list
  obtain ⟨i1, i2, i3, -, -⟩ := replace_along (y := x) (y' := y') L₁ _ hyA hy'A
    fun e he => ⟨hfst1 e he, hsnd1 e he, fun h => hy'S (h ▸ (hmem1 e he).1),
      fun h => hy'S (h ▸ (hmem1 e he).2), hadj2 _ (hmem1 e he).1 (hfst1 e he),
      hadj2 _ (hmem1 e he).2 (hsnd1 e he)⟩
  set A := init (L₁ ++ (x, o) :: L₂) with hA
  set B := after A L₁ with hB
  have hy'B : y' ∉ B.erase x := by
    intro h
    rcases mem_or_mem_of_mem_after L₁ A y' (Finset.mem_of_mem_erase h) with h' | h'
    · exact hy'A h'
    · exact hy'S (hsnd _ (by simp [h']))
  have hstep : step (insert y' (B.erase x)) (y', o) = step B (x, o) := by
    simp only [step]
    rw [Finset.erase_insert hy'B]
  have hBsub : ∀ z ∈ B.erase x, z < y' ↔ z < x := by
    intro z hz
    obtain ⟨hzx, hzB⟩ := Finset.mem_erase.1 hz
    have hzf : z ∈ (L₁ ++ (x, o) :: L₂).map Prod.fst := by
      rcases mem_or_mem_of_mem_after L₁ A z hzB with h' | h'
      · exact hAsub z h'
      · exact hsnd _ (by simp [h'])
    exact (hadj1 z hzf hzx).symm
  have hAsub' : ∀ z ∈ A.erase x, z < y' ↔ z < x := fun z hz =>
    (hadj1 z (hAsub z (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)).symm
  have hsym : sym (insert y' (B.erase x)) (y', o) = sym B (x, o) := by
    have h1 : rank (insert y' (B.erase x)) y' = rank B x := by
      rw [rank_insert hy'B, rank_erase hxB x]
      simp only [lt_irrefl, if_false, add_zero]
      unfold rank
      rw [Finset.filter_congr hBsub]
    have h2 : rank ((insert y' (B.erase x)).erase y') o = rank (B.erase x) o := by
      rw [Finset.erase_insert hy'B]
    have h3 : decide (y' < o) = decide (x < o) := by
      rw [decide_eq_decide]
      exact (hadj2 o hof hox).symm
    show (rank (insert y' (B.erase x)) y', rank ((insert y' (B.erase x)).erase y') o,
      decide (y' < o)) = (rank B x, rank (B.erase x) o, decide (x < o))
    rw [h1, h2, h3]
  have hsym0 : sym A (x, y') = (p, p, b) := by
    have h1 : rank (A.erase x) y' = p := by
      have h := rank_erase hyA x
      simp only [lt_irrefl, if_false, add_zero] at h
      rw [← hrank, h]
      unfold rank
      rw [Finset.filter_congr hAsub']
    have h3 : decide (x < y') = b := by
      cases b <;> simp [hyb]
    show (rank A x, rank (A.erase x) y', decide (x < y')) = (p, p, b)
    rw [hrank, h1, h3]
  have hrunsE' : Runs A ((x, y') :: (L₁ ++ (y', o) :: L₂)) := by
    refine ⟨hyA, hy'A, ?_⟩
    show Runs (insert y' (A.erase x)) (L₁ ++ (y', o) :: L₂)
    rw [runs_append, i1]
    refine ⟨i3 hr1, Finset.mem_insert_self _ _, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨hoy', fun _ => hoB⟩
    · rw [hstep]
      exact hr2
  have hinit : init ((x, y') :: (L₁ ++ (y', o) :: L₂)) = A :=
    hv'.init_eq_of_runs hrunsE' fun z hz => by
      have := hAsub z hz
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at this ⊢
      tauto
  have hcol' : Coloured χ ((x, y') :: (L₁ ++ (y', o) :: L₂)) := by
    simp only [coloured_cons, coloured_append] at hcol ⊢
    exact ⟨hχy'.symm, hcol.1, hχy'.trans hcol.2.1, hcol.2.2⟩
  refine ⟨(x, y') :: (L₁ ++ (y', o) :: L₂), hv', MoveEquiv.trans hv₁ hm1 hm2, ?_, hcol', ?_, ?_⟩
  · unfold strands
    rw [hinit]
  · rw [hinit]
  · rw [hinit]
    show sym A (x, y') :: jw (insert y' (A.erase x)) (L₁ ++ (y', o) :: L₂) = _
    rw [hsym0, jw_append, jw_append, i2, i1]
    show _ :: (jw A L₁ ++ sym (insert y' (B.erase x)) (y', o) ::
      jw (step (insert y' (B.erase x)) (y', o)) L₂) = _
    rw [hsym, hstep]
    rfl

/-- A jump without crossing of the strand of rank `p`, upwards or downwards as `b` says, may be
inserted at any place of a valid coloured list of real events; the colours of the strands do
not change. -/
theorem exists_insert_hop (hc : DenseColours χ) {E : List (ℝ × ℝ)} (hv : Valid E)
    (hcol : Coloured χ E) {J₁ J₂ : List (ℕ × ℕ × Bool)} (hJ : jw (init E) E = J₁ ++ J₂) {p : ℕ}
    (hp : p < strands E) (b : Bool) :
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labels χ (init E) ∧
      jw (init E') E' = J₁ ++ (p, p, b) :: J₂ := by
  obtain ⟨E₀, hv₀, hm₀, hs₀, hcol₀, hl₀, hj₀⟩ := hv.exists_rotate_jw hcol hJ
  obtain ⟨E₁, hv₁, hm₁, hs₁, hcol₁, hl₁, hj₁⟩ :=
    exists_insert_hop_front hc hv₀ hcol₀ (p := p) (by rw [hs₀]; exact hp) b
  have hj₁' : jw (init E₁) E₁ = ((p, p, b) :: J₂) ++ J₁ := by
    rw [hj₁, hj₀]
    rfl
  obtain ⟨E₂, hv₂, hm₂, hs₂, hcol₂, hl₂, hj₂⟩ := hv₁.exists_rotate_jw hcol₁ hj₁'
  refine ⟨E₂, hv₂, MoveEquiv.trans hv₁ (MoveEquiv.trans hv₀ hm₀ hm₁) hm₂,
    by rw [hs₂, hs₁, hs₀], hcol₂, ?_, hj₂⟩
  rw [hl₂, hl₁, hl₀, labelsAfter_cons, labelStep_hop, ← labelsAfter_append, ← hJ]
  exact hv.labelsAfter_init hcol

end Events

end Grid
