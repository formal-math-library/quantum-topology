/-
Splitting and merging the jumps of a valid list of events.
-/
import Canon.Lemmas.Grid.EventRotate
import Mathlib.Tactic.Linarith

/-!
# Splitting and merging jumps

A jump of a valid coloured list of real events from the rank `p` to the rank `q` may be split
into a jump from `p` to any rank `r` followed by a jump from `r` to `q`, and two successive
jumps of one strand may be merged.  In particular every valid coloured list is joined by
labelled grid moves to one with the same braid word and the same colours of its strands in
which every jump makes at most one crossing.
-/

namespace Grid

namespace Events

section Order

variable {H : Type*} [LinearOrder H]

/-- A list of events whose list of jumps has a given jump at a given place splits at this
place into the events before it, the event that makes the jump and the events after it. -/
private theorem exists_of_jw_eq {A : Finset H} {E : List (H × H)}
    {J₁ J₂ : List (ℕ × ℕ × Bool)} {j : ℕ × ℕ × Bool} (h : jw A E = J₁ ++ j :: J₂) :
    ∃ L₁ e L₂, E = L₁ ++ e :: L₂ ∧ jw A L₁ = J₁ ∧ sym (after A L₁) e = j ∧
      jw (step (after A L₁) e) L₂ = J₂ := by
  induction J₁ generalizing A E with
  | nil =>
    cases E with
    | nil => simp [jw] at h
    | cons e E =>
      simp only [jw, List.nil_append, List.cons.injEq] at h
      exact ⟨[], e, E, rfl, rfl, h.1, h.2⟩
  | cons j₁ J₁ ih =>
    cases E with
    | nil => simp [jw] at h
    | cons e₁ E =>
      simp only [jw, List.cons_append, List.cons.injEq] at h
      obtain ⟨L₁, e, L₂, rfl, h₁, h₂, h₃⟩ := ih h.2
      exact ⟨e₁ :: L₁, e, L₂, rfl, by simp [jw, h.1, h₁], h₂, h₃⟩

/-- A row that carries a strand after some events carried one before them or is reached by one
of them. -/
private theorem mem_of_mem_after {A : Finset H} {L : List (H × H)} {y : H}
    (h : y ∈ after A L) : y ∈ A ∨ y ∈ L.map Prod.snd := by
  induction L generalizing A with
  | nil => exact Or.inl h
  | cons e L ih =>
    rcases ih (A := step A e) h with h' | h'
    · rw [step, Finset.mem_insert] at h'
      rcases h' with rfl | h'
      · exact Or.inr (by simp)
      · exact Or.inl (Finset.mem_of_mem_erase h')
    · exact Or.inr (by simp [h'])

/-- The rows that carry a strand on the left of a list of events are heights that are left by
an event of the list. -/
private theorem mem_fst_of_mem_init {E : List (H × H)} {y : H} (h : y ∈ init E) :
    y ∈ E.map Prod.fst := by
  rw [init, Finset.mem_filter, List.mem_toFinset] at h
  exact h.1

/-- A height that does not occur in a valid list carries no strand along it. -/
private theorem not_mem_after_init {L₁ L₂ : List (H × H)} (hv : Valid (L₁ ++ L₂)) {h : H}
    (hh : h ∉ (L₁ ++ L₂).map Prod.fst) : h ∉ after (init (L₁ ++ L₂)) L₁ := by
  intro hm
  rcases mem_of_mem_after hm with h' | h'
  · exact hh (mem_fst_of_mem_init h')
  · refine hh ((hv.2.2.1 h).mpr ?_)
    rw [List.map_append, List.mem_append]
    exact Or.inl h'

/-- Going to a row that carries no strand and from there to another row has the same effect as
going to that row directly. -/
private theorem step_step_eq {B : Finset H} {x h : H} (o : H) (hh : h ∉ B) :
    step (step B (x, h)) (h, o) = step B (x, o) := by
  simp only [step]
  rw [Finset.erase_insert fun hm => hh (Finset.mem_of_mem_erase hm)]

/-- The rows below a row that has just been reached are the rows below it before the jump. -/
private theorem filter_step_lt {B : Finset H} (x h : H) :
    (step B (x, h)).filter (· < h) = (B.erase x).filter (· < h) := by
  simp [step, Finset.filter_insert]

/-- Leaving a row that has just been reached, and that carried no strand before, gives back
the rows before the jump without the row that was left. -/
private theorem erase_step {B : Finset H} (x : H) {h : H} (hh : h ∉ B) :
    (step B (x, h)).erase h = B.erase x := by
  simp only [step]
  exact Finset.erase_insert fun hm => hh (Finset.mem_of_mem_erase hm)

/-- Splitting an event of a valid list at a new height does not change the rows that carry a
strand on the left of the first event. -/
private theorem init_split {L₁ L₂ : List (H × H)} {x o h : H}
    (hv : Valid (L₁ ++ (x, o) :: L₂)) (hh : h ∉ (L₁ ++ (x, o) :: L₂).map Prod.fst) :
    init (L₁ ++ (x, h) :: (h, o) :: L₂) = init (L₁ ++ (x, o) :: L₂) := by
  have hB := not_mem_after_init hv hh
  have hr := hv.runs_init
  rw [runs_append] at hr
  obtain ⟨hr₁, hx, ho, hr₂⟩ := hr
  have hoh : o ≠ h := by
    rintro rfl
    exact hh ((hv.2.2.1 o).mpr (by simp))
  refine (hv.split_fwd hh).init_eq_of_runs ?_ ?_
  · rw [runs_append]
    refine ⟨hr₁, hx, hB, Finset.mem_insert_self _ _, ?_, ?_⟩
    · simp only [step, Finset.mem_insert, not_or]
      exact ⟨hoh, fun hm => ho (Finset.mem_of_mem_erase hm)⟩
    · rw [step_step_eq o hB]
      exact hr₂
  · intro y hy
    have := mem_fst_of_mem_init hy
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at this ⊢
    tauto

/-- Two rows of a finite set with the same number of rows of the set below them are equal. -/
private theorem eq_of_card_filter_lt_eq {S : Finset H} {y y' : H} (hy : y ∈ S) (hy' : y' ∈ S)
    (h : (S.filter (· < y)).card = (S.filter (· < y')).card) : y = y' := by
  by_contra hne
  have key : ∀ {a b : H}, a ∈ S → a < b →
      (S.filter (· < a)).card < (S.filter (· < b)).card := by
    intro a b ha hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset fun z hz => Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hz).1, lt_trans (Finset.mem_filter.1 hz).2 hab⟩]
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, fun hm => lt_irrefl a (Finset.mem_filter.1 hm).2⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (key hy hlt).ne h
  · exact (key hy' hlt).ne' h

omit [LinearOrder H] in
/-- Merging two successive events of a valid list, the second of which leaves the row that the
first reaches, gives a valid list in which this row does not occur, provided that the merged
event does not end where it starts. -/
private theorem Valid.merge {L₁ L₂ : List (H × H)} {x o h : H}
    (hv : Valid (L₁ ++ (x, h) :: (h, o) :: L₂)) (hxo : x ≠ o) :
    Valid (L₁ ++ (x, o) :: L₂) ∧ h ∉ (L₁ ++ (x, o) :: L₂).map Prod.fst := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
    List.mem_append, List.mem_cons, not_or] at h₁ h₂ h₃
  obtain ⟨n₁, ⟨⟨hxh, hxL₂⟩, hhL₂, n₂⟩, d₁⟩ := h₁
  obtain ⟨m₁, ⟨⟨hho, hhL₂'⟩, hoL₂, m₂⟩, d₂⟩ := h₂
  have hhx : ¬h = x := fun e => hxh e.symm
  have hhL₁ : h ∉ L₁.map Prod.fst := fun hm => d₁ h hm h (Or.inr (Or.inl rfl)) rfl
  have hhL₁' : h ∉ L₁.map Prod.snd := fun hm => d₂ h hm h (Or.inl rfl) rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
      List.mem_cons]
    exact ⟨n₁, ⟨hxL₂, n₂⟩, fun a ha b hb => d₁ a ha b (hb.imp_right Or.inr)⟩
  · simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
      List.mem_cons]
    exact ⟨m₁, ⟨hoL₂, m₂⟩, fun a ha b hb => d₂ a ha b (Or.inr hb)⟩
  · intro y
    have := h₃ y
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rcases eq_or_ne y h with rfl | hy
    · simp only [hhL₁, hhx, hhL₂, hhL₁', hho, hhL₂', or_self]
    · simpa only [hy, false_or] using this
  · intro e he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    · exact h₄ e (by simp [he])
    · exact hxo
    · exact h₄ e (by simp [he])
  · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or]
    exact ⟨hhL₁, hhx, hhL₂⟩

end Order

/-- For a finite set of real heights, a set `S` of some of them and a number `r` not larger
than the number of rows of `S`, there is an interval of new heights with exactly `r` rows of `S`
below each of them. -/
private theorem exists_height {F S : Finset ℝ} (hS : S ⊆ F) {r : ℕ} (hr : r ≤ S.card) :
    ∃ a b : ℝ, a < b ∧ ∀ h : ℝ, a < h → h < b → h ∉ F ∧ (S.filter (· < h)).card = r := by
  induction r with
  | zero =>
    obtain ⟨b, hb⟩ := F.bddBelow
    refine ⟨b - 2, b - 1, by linarith, fun h _ h2 => ⟨fun hm => ?_, ?_⟩⟩
    · have := hb (Finset.mem_coe.2 hm)
      linarith
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hlt
      have := hb (Finset.mem_coe.2 (hS hy))
      linarith
  | succ r ih =>
    obtain ⟨a₀, b₀, hab₀, H₀⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨h₀, hh₀, hc⟩ : ∃ h₀ : ℝ, h₀ ∉ F ∧ (S.filter (· < h₀)).card = r :=
      ⟨(a₀ + b₀) / 2, H₀ _ (by linarith) (by linarith)⟩
    have hne : (S.filter fun y => ¬y < h₀).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_filter_add_card_filter_not (s := S) fun y => y < h₀
      omega
    obtain ⟨m, hm, hmin⟩ : ∃ m ∈ S.filter fun y => ¬y < h₀,
        ∀ y ∈ S.filter fun y => ¬y < h₀, m ≤ y :=
      ⟨_, Finset.min'_mem _ hne, fun y hy => Finset.min'_le _ y hy⟩
    rw [Finset.mem_filter] at hm
    have hlt : h₀ < m := lt_of_le_of_ne (not_lt.mp hm.2) fun h => hh₀ (h ▸ hS hm.1)
    obtain ⟨m', hm', hnext⟩ : ∃ m' > m, ∀ f ∈ F, m < f → m' ≤ f := by
      by_cases hG : (F.filter fun f => m < f).Nonempty
      · exact ⟨(F.filter fun f => m < f).min' hG,
          (Finset.mem_filter.1 (Finset.min'_mem _ hG)).2,
          fun f hf hmf => Finset.min'_le _ f (Finset.mem_filter.2 ⟨hf, hmf⟩)⟩
      · exact ⟨m + 1, by linarith,
          fun f hf hmf => (hG ⟨f, Finset.mem_filter.2 ⟨hf, hmf⟩⟩).elim⟩
    refine ⟨m, m', hm', fun h h1 h2 => ⟨fun hmem => ?_, ?_⟩⟩
    · have := hnext _ hmem h1
      linarith
    · have hset : S.filter (· < h) = insert m (S.filter (· < h₀)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hy, hylt⟩
          by_cases hy0 : y < h₀
          · exact Or.inr ⟨hy, hy0⟩
          · left
            rcases (hmin y (Finset.mem_filter.2 ⟨hy, hy0⟩)).lt_or_eq with h3 | h3
            · have := hnext y (hS hy) h3
              linarith
            · exact h3.symm
        · rintro (rfl | ⟨hy, hy0⟩)
          · exact ⟨hm.1, h1⟩
          · exact ⟨hy, by linarith⟩
      have hmn : m ∉ S.filter (· < h₀) := fun hmem => hm.2 (Finset.mem_filter.1 hmem).2
      rw [hset, Finset.card_insert_of_notMem hmn, hc]

variable {l : ℕ} {χ : ℝ → Fin l}

/-- A jump from the rank `p` to the rank `q` may be split into a jump from `p` to any rank `r`
and a jump from `r` to `q`; the colours of the strands do not change. -/
theorem exists_split (hc : DenseColours χ) {E : List (ℝ × ℝ)} (hv : Valid E)
    (hcol : Coloured χ E) {J₁ J₂ : List (ℕ × ℕ × Bool)}
    {p q : ℕ} {u : Bool} (hJ : jw (init E) E = J₁ ++ (p, q, u) :: J₂) {r : ℕ}
    (hr : r < strands E) :
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labels χ (init E) ∧
      ∃ u₁ u₂ : Bool, jw (init E') E' = J₁ ++ (p, r, u₁) :: (r, q, u₂) :: J₂ := by
  obtain ⟨L₁, ⟨x, o⟩, L₂, rfl, hJ₁, hs, hJ₂⟩ := exists_of_jw_eq hJ
  have hrun := hv.runs_init
  rw [runs_append] at hrun
  obtain ⟨hr₁, hx, -, -⟩ := hrun
  have hcard : r ≤ ((after (init (L₁ ++ (x, o) :: L₂)) L₁).erase x).card := by
    rw [Finset.card_erase_of_mem hx, hr₁.card_after]
    have : strands (L₁ ++ (x, o) :: L₂) = (init (L₁ ++ (x, o) :: L₂)).card := rfl
    omega
  have hsub : (after (init (L₁ ++ (x, o) :: L₂)) L₁).erase x ⊆
      ((L₁ ++ (x, o) :: L₂).map Prod.fst).toFinset := by
    intro y hy
    rw [List.mem_toFinset]
    by_contra hyn
    exact not_mem_after_init hv hyn (Finset.mem_of_mem_erase hy)
  obtain ⟨a, b, hab, H⟩ := exists_height hsub hcard
  obtain ⟨h, h1, h2, hχh⟩ := hc (χ x) a b hab
  obtain ⟨hh, hcount⟩ := H h h1 h2
  rw [List.mem_toFinset] at hh
  have hB := not_mem_after_init hv hh
  have hinit := init_split hv hh
  simp only [sym, Prod.mk.injEq] at hs
  obtain ⟨hp, hq, -⟩ := hs
  have hcol' : Coloured χ (L₁ ++ (x, h) :: (h, o) :: L₂) := by
    simp only [coloured_cons, coloured_append] at hcol ⊢
    exact ⟨hcol.1, hχh.symm, hχh.trans hcol.2.1, hcol.2.2⟩
  refine ⟨L₁ ++ (x, h) :: (h, o) :: L₂, hv.split_fwd hh, moveEquiv_split_fwd hv hcol hh hχh,
    by rw [strands, strands, hinit], hcol', by rw [hinit], decide (x < h), decide (h < o), ?_⟩
  rw [hinit, jw_append, hJ₁]
  congr 1
  simp only [jw, sym]
  rw [step_step_eq o hB, hJ₂, hp, filter_step_lt, erase_step x hB, hcount, hq]

/-- Two successive jumps of one strand, from the rank `p` to the rank `r` and from there to a
rank `q` different from `p`, may be merged into one jump from `p` to `q`; the colours of the
strands do not change. -/
theorem exists_merge {E : List (ℝ × ℝ)} (hv : Valid E) (hcol : Coloured χ E)
    {J₁ J₂ : List (ℕ × ℕ × Bool)}
    {p q r : ℕ} {u₁ u₂ : Bool} (hJ : jw (init E) E = J₁ ++ (p, r, u₁) :: (r, q, u₂) :: J₂)
    (hpq : p ≠ q) :
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labels χ (init E) ∧
      ∃ u : Bool, jw (init E') E' = J₁ ++ (p, q, u) :: J₂ := by
  obtain ⟨L₁, ⟨x, h⟩, L₂', rfl, hJ₁, hs₁, hJ'⟩ := exists_of_jw_eq hJ
  cases L₂' with
  | nil => simp [jw] at hJ'
  | cons e₂ L₂ =>
    obtain ⟨h', o⟩ := e₂
    simp only [jw, List.cons.injEq] at hJ'
    obtain ⟨hs₂, hJ₂⟩ := hJ'
    have hrun := hv.runs_init
    rw [runs_append] at hrun
    obtain ⟨-, -, hhB, hh', -, -⟩ := hrun
    simp only [sym, Prod.mk.injEq] at hs₁ hs₂
    obtain ⟨hp, hr₁, -⟩ := hs₁
    obtain ⟨hr₂, hq, -⟩ := hs₂
    have : h' = h := eq_of_card_filter_lt_eq hh' (Finset.mem_insert_self _ _)
      (by rw [hr₂, filter_step_lt, hr₁])
    subst this
    rw [erase_step x hhB] at hq
    have hxo : x ≠ o := by
      rintro rfl
      apply hpq
      rw [← hp, ← hq]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun hy => ⟨⟨hy.2.ne, hy.1⟩, hy.2⟩, fun hy => ⟨hy.1.2, hy.2⟩⟩
    obtain ⟨hv₀, hh⟩ := hv.merge hxo
    have hinit := init_split hv₀ hh
    have hcol₀ : Coloured χ (L₁ ++ (x, o) :: L₂) := by
      simp only [coloured_cons, coloured_append] at hcol ⊢
      exact ⟨hcol.1, hcol.2.1.trans hcol.2.2.1, hcol.2.2.2⟩
    have hχh : χ h' = χ x := by
      simp only [coloured_cons, coloured_append] at hcol
      exact hcol.2.1.symm
    refine ⟨L₁ ++ (x, o) :: L₂, hv₀, (moveEquiv_split_fwd hv₀ hcol₀ hh hχh).symm,
      by rw [strands, strands, hinit], hcol₀, by rw [hinit], decide (x < o), ?_⟩
    rw [← hinit, jw_append, hJ₁]
    congr 1
    simp only [jw, sym]
    rw [← step_step_eq o hhB, hJ₂, hp, hq]

/-- The crossings of a jump upwards: the first crossing, then the others. -/
private theorem letters_succ_append {p q : ℕ} (h : p + 1 ≤ q) :
    letters p (p + 1) ++ letters (p + 1) q = letters p q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : p ≤ p + 1 + k := by omega
  have h2 : p + 1 + k - p = k + 1 := by omega
  simp [letters, h1, h2, List.range'_succ]

/-- The crossings of a jump downwards: the first crossing, then the others. -/
private theorem letters_pred_append {p q : ℕ} (h : q + 1 ≤ p) :
    letters p (p - 1) ++ letters (p - 1) q = letters p q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : ¬q + 1 + k ≤ q + 1 + k - 1 := by omega
  have h2 : q + 1 + k - (q + 1 + k - 1) = 1 := by omega
  have h3 : ¬q + 1 + k ≤ q := by omega
  have h4 : q + 1 + k - q = k + 1 := by omega
  have h5 : q + 1 + k - 1 = q + k := by omega
  rw [letters, if_neg h1, h2, h5, letters.eq_1 (q + 1 + k) q, if_neg h3, h4,
    List.range'_1_concat (s := q) (n := k)]
  by_cases hk : k = 0
  · subst hk
    simp [letters]
  · have h6 : ¬q + k ≤ q := by omega
    have h7 : q + k - q = k := by omega
    simp [letters, h6, h7]

/-- Every valid coloured list of real events is joined by labelled grid moves to a valid
coloured list with the same number of strands, the same colours of the strands and the same
braid word in which every jump makes at most one crossing: induction on the number of crossings
in excess. -/
private theorem exists_unit_aux (hc : DenseColours χ) (n : ℕ) : ∀ E : List (ℝ × ℝ), Valid E →
    Coloured χ E → ((jw (init E) E).map fun j => j.1 - j.2.1 + (j.2.1 - j.1) - 1).sum ≤ n →
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labels χ (init E) ∧
      word E' = word E ∧ ∀ j ∈ jw (init E') E', j.1 ≤ j.2.1 + 1 ∧ j.2.1 ≤ j.1 + 1 := by
  induction n with
  | zero =>
    intro E hv hcol hsum
    refine ⟨E, hv, MoveEquiv.refl E, rfl, hcol, rfl, rfl, fun j hj => ?_⟩
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun j : ℕ × ℕ × Bool => j.1 - j.2.1 + (j.2.1 - j.1) - 1) hj)
    omega
  | succ n ih =>
    intro E hv hcol hsum
    by_cases hall : ∀ j ∈ jw (init E) E, j.1 ≤ j.2.1 + 1 ∧ j.2.1 ≤ j.1 + 1
    · exact ⟨E, hv, MoveEquiv.refl E, rfl, hcol, rfl, rfl, hall⟩
    · push Not at hall
      obtain ⟨⟨p, q, u⟩, hj, hbad⟩ := hall
      obtain ⟨J₁, J₂, hJ⟩ := List.append_of_mem hj
      have hlt := hv.lt_of_mem_jw hj
      dsimp only at hbad hlt
      obtain ⟨r, hrs, hw, hm⟩ : ∃ r, r < strands E ∧ letters p r ++ letters r q = letters p q ∧
          (p - r + (r - p) - 1) + (r - q + (q - r) - 1) + 1 = p - q + (q - p) - 1 := by
        by_cases hpq : p ≤ q
        · exact ⟨p + 1, by omega, letters_succ_append (by omega), by omega⟩
        · exact ⟨p - 1, by omega, letters_pred_append (by omega), by omega⟩
      obtain ⟨E₁, hv₁, hm₁, hs₁, hcol₁, hl₁, u₁, u₂, hJ₁⟩ := exists_split hc hv hcol hJ hrs
      obtain ⟨E', hv', hm', hs', hcol', hl', hw', hunit⟩ := ih E₁ hv₁ hcol₁ (by
        rw [hJ₁]
        rw [hJ] at hsum
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum ⊢
        omega)
      refine ⟨E', hv', hm₁.trans hv₁ hm', hs'.trans hs₁, hcol', hl'.trans hl₁, ?_, hunit⟩
      rw [hw', word, word, hJ₁, hJ]
      simp [wordOf, ← hw]

/-- Every valid coloured list of real events is joined by labelled grid moves to a valid
coloured list with the same number of strands, the same colours of the strands and the same
braid word in which every jump makes at most one crossing. -/
theorem exists_unit (hc : DenseColours χ) {E : List (ℝ × ℝ)} (hv : Valid E)
    (hcol : Coloured χ E) :
    ∃ E' : List (ℝ × ℝ), Valid E' ∧ MoveEquiv χ E E' ∧ strands E' = strands E ∧
      Coloured χ E' ∧ labels χ (init E') = labels χ (init E) ∧
      word E' = word E ∧ ∀ j ∈ jw (init E') E', j.1 ≤ j.2.1 + 1 ∧ j.2.1 ≤ j.1 + 1 :=
  exists_unit_aux hc _ E hv hcol le_rfl

end Events

end Grid
