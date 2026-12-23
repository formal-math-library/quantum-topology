/-
Standard Young tableaux as sequences of cells.
-/
import Canon.Combinatorics.Young.Diagram
import Canon.Lemmas.Hecke.Seminormal.Young

/-!
# Standard Young tableaux as sequences of cells

A standard Young tableau with `n` cells is determined by the sequence of its cells in the order of
their numbers (`StandardTableau.equivStd`).
-/

namespace Published3.StandardTableau

open HeckeAlgebraB.Seminormal

variable {μ : YoungDiagram} {n : ℕ}

/-- Two standard tableaux with the same numbers are equal. -/
theorem ext {s t : StandardYoungTableau μ} (h : ∀ i j, s.entry i j = t.entry i j) : s = t := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  obtain rfl : s = t := SemistandardYoungTableau.ext h
  rfl

/-- The numbers of a standard tableau increase weakly with the cells. -/
theorem entry_le (t : StandardYoungTableau μ) {c d : ℕ × ℕ} (h : c ≤ d) (hd : d ∈ μ) :
    t.entry c.1 c.2 ≤ t.entry d.1 d.2 :=
  (t.toSemistandardYoungTableau.row_weak_of_le h.2 (μ.up_left_mem h.1 le_rfl hd)).trans
    (t.toSemistandardYoungTableau.col_weak h.1 hd)

/-- Every number of a standard tableau stands in a cell. -/
theorem exists_cell (hμ : μ.card = n) (t : StandardYoungTableau μ) (i : Fin n) :
    ∃ c ∈ μ, t.entry c.1 c.2 = i + 1 :=
  t.bijOn'.surjOn ⟨Nat.le_add_left _ _, by rw [← YoungDiagram.card, hμ]; exact i.isLt⟩

/-- The cell with the number `i + 1`. -/
noncomputable def cell (hμ : μ.card = n) (t : StandardYoungTableau μ) (i : Fin n) : ℕ × ℕ :=
  (exists_cell hμ t i).choose

theorem cell_mem (hμ : μ.card = n) (t : StandardYoungTableau μ) (i : Fin n) : cell hμ t i ∈ μ :=
  (exists_cell hμ t i).choose_spec.1

theorem entry_cell (hμ : μ.card = n) (t : StandardYoungTableau μ) (i : Fin n) :
    t.entry (cell hμ t i).1 (cell hμ t i).2 = i + 1 :=
  (exists_cell hμ t i).choose_spec.2

/-- The cell of a number is the only one with this number. -/
theorem eq_cell (hμ : μ.card = n) (t : StandardYoungTableau μ) (i : Fin n) {c : ℕ × ℕ} (hc : c ∈ μ)
    (h : t.entry c.1 c.2 = i + 1) : c = cell hμ t i :=
  t.bijOn'.injOn hc (cell_mem hμ t i) (h.trans (entry_cell hμ t i).symm)

/-- Every cell carries a number. -/
theorem exists_entry (hμ : μ.card = n) (t : StandardYoungTableau μ) {c : ℕ × ℕ} (hc : c ∈ μ) :
    ∃ i : Fin n, t.entry c.1 c.2 = i + 1 := by
  obtain ⟨h₁, h₂⟩ : 1 ≤ t.entry c.1 c.2 ∧ t.entry c.1 c.2 ≤ μ.card := t.bijOn'.mapsTo hc
  rw [hμ] at h₂
  exact ⟨⟨t.entry c.1 c.2 - 1, by omega⟩, by simp only; omega⟩

/-- The cells in the order of their numbers form a standard sequence. -/
theorem isStd_cell (hμ : μ.card = n) (t : StandardYoungTableau μ) : IsStd μ.cells (cell hμ t) where
  injective i j h := Fin.ext <| by
    have := (entry_cell hμ t i).symm.trans (h ▸ entry_cell hμ t j)
    omega
  mem_iff c := by
    refine ⟨fun hc => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := exists_entry hμ t hc
      exact ⟨i, (eq_cell hμ t i hc hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact cell_mem hμ t i
  mono i j h := by
    have := entry_le t h (cell_mem hμ t j)
    rw [entry_cell, entry_cell] at this
    exact Fin.le_def.2 (by omega)

/-- The place of a cell in a standard sequence. -/
theorem exists_place (s : Std μ.cells n) {c : ℕ × ℕ} (hc : c ∈ μ) : ∃ i, s.1 i = c :=
  (s.2.mem_iff c).1 hc

open Classical in
/-- The standard tableau of a standard sequence of cells. -/
noncomputable def ofSequence (hμ : μ.card = n) (s : Std μ.cells n) : StandardYoungTableau μ where
  entry a b := if h : (a, b) ∈ μ then ((exists_place s h).choose : ℕ) + 1 else 0
  row_weak' {a b₁ b₂} hb h₂ := by
    have h₁ : (a, b₁) ∈ μ := μ.up_left_mem le_rfl hb.le h₂
    rw [dif_pos h₁, dif_pos h₂]
    refine Nat.succ_le_succ (s.2.mono _ _ ?_)
    rw [(exists_place s h₁).choose_spec, (exists_place s h₂).choose_spec]
    exact ⟨le_rfl, hb.le⟩
  col_strict' {a₁ a₂ b} ha h₂ := by
    have h₁ : (a₁, b) ∈ μ := μ.up_left_mem ha.le le_rfl h₂
    rw [dif_pos h₁, dif_pos h₂]
    refine Nat.succ_lt_succ (lt_of_le_of_ne (s.2.mono _ _ ?_) fun h => ?_)
    · rw [(exists_place s h₁).choose_spec, (exists_place s h₂).choose_spec]
      exact ⟨ha.le, le_rfl⟩
    · have := (exists_place s h₁).choose_spec.symm.trans
        (Fin.ext h ▸ (exists_place s h₂).choose_spec)
      exact ha.ne (congrArg Prod.fst this)
  zeros' h := dif_neg h
  bijOn' := by
    refine ⟨fun c hc => ?_, fun c hc d hd h => ?_, fun j hj => ?_⟩
    · have hc' : (c.1, c.2) ∈ μ := hc
      change dite _ _ _ ∈ _
      rw [dif_pos hc', ← YoungDiagram.card, hμ]
      exact ⟨Nat.le_add_left _ _, (exists_place s hc').choose.isLt⟩
    · have hc' : (c.1, c.2) ∈ μ := hc
      have hd' : (d.1, d.2) ∈ μ := hd
      change dite _ _ _ = dite _ _ _ at h
      rw [dif_pos hc', dif_pos hd'] at h
      exact (exists_place s hc').choose_spec.symm.trans
        (Fin.ext (Nat.succ_injective h) ▸ (exists_place s hd').choose_spec)
    · obtain ⟨h₁, h₂⟩ : 1 ≤ j ∧ j ≤ μ.card := hj
      rw [hμ] at h₂
      have hm : s.1 ⟨j - 1, by omega⟩ ∈ μ := s.2.mem _
      refine ⟨s.1 ⟨j - 1, by omega⟩, hm, ?_⟩
      change dite _ _ _ = _
      have := congrArg Fin.val (s.2.injective (exists_place s hm).choose_spec)
      rw [dif_pos hm, this]
      simp only
      omega

/-- The numbers in the tableau of a standard sequence. -/
theorem entry_ofSequence (hμ : μ.card = n) (s : Std μ.cells n) (i : Fin n) :
    (ofSequence hμ s).entry (s.1 i).1 (s.1 i).2 = i + 1 := by
  have hm : s.1 i ∈ μ := s.2.mem i
  change dite _ _ _ = _
  rw [dif_pos hm, s.2.injective (exists_place s hm).choose_spec]

/-- **Standard tableaux as standard sequences of cells.** -/
noncomputable def equivStd (hμ : μ.card = n) : StandardYoungTableau μ ≃ Std μ.cells n where
  toFun t := ⟨cell hμ t, isStd_cell hμ t⟩
  invFun s := ofSequence hμ s
  left_inv t := ext fun a b => by
    by_cases h : (a, b) ∈ μ
    · obtain ⟨i, hi⟩ := exists_entry hμ t h
      have := eq_cell hμ t i h hi
      have h' := entry_ofSequence hμ ⟨cell hμ t, isStd_cell hμ t⟩ i
      simp only at h'
      rw [← this] at h'
      exact h'.trans hi.symm
    · rw [(ofSequence hμ _).zeros' h, t.zeros' h]
  right_inv s := Subtype.ext <| funext fun i =>
    (eq_cell hμ _ i (s.2.mem i) (entry_ofSequence hμ s i)).symm

end Published3.StandardTableau
