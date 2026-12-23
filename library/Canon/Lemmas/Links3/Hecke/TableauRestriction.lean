/-
Restriction of standard Young tableaux to their small entries.
-/
import Canon.Lemmas.Links3.Hecke.StandardTableau
import Mathlib.Order.Interval.Finset.Nat

/-!
# Restriction of standard Young tableaux

The cells of a standard tableau with the entries `1, …, m` form a Young diagram, and the tableau
restricts to a standard tableau of this diagram. For tableaux with `n + 1` cells and `m = n` this is
a bijection with the standard tableaux of the diagrams that have one cell less.

* `StandardTableau.shape t m`: the diagram of the entries at most `m`.
* `StandardTableau.restrict t`: the restriction of `t` to this diagram.
* `StandardTableau.extend s`: the tableau with one cell more, which has the largest entry.
* `StandardTableau.restrictEquiv`: the bijection.
-/

namespace Published3.StandardTableau

variable {μ ν : YoungDiagram} {n : ℕ}

/-- The diagram of the cells of a standard tableau with entries at most `m`. -/
def shape (t : StandardYoungTableau ν) (m : ℕ) : YoungDiagram where
  cells := {c ∈ ν.cells | t.entry c.1 c.2 ≤ m}
  isLowerSet d c h hd := by
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hd ⊢
    exact ⟨ν.up_left_mem h.1 h.2 hd.1, (entry_le t h hd.1).trans hd.2⟩

theorem mem_shape (t : StandardYoungTableau ν) {m : ℕ} {c : ℕ × ℕ} :
    c ∈ shape t m ↔ c ∈ ν ∧ t.entry c.1 c.2 ≤ m := by
  simp [shape, ← YoungDiagram.mem_cells]

theorem shape_le (t : StandardYoungTableau ν) (m : ℕ) : shape t m ≤ ν :=
  fun _ h => ((mem_shape t).1 h).1

theorem bijOn_shape (t : StandardYoungTableau ν) {m : ℕ} (hm : m ≤ ν.cells.card) :
    Set.BijOn (fun c : ℕ × ℕ => t.entry c.1 c.2) (shape t m : Set (ℕ × ℕ)) (Set.Icc 1 m) := by
  refine ⟨fun c hc => ?_, t.bijOn'.injOn.mono (shape_le t m), fun a ha => ?_⟩
  · exact ⟨(t.bijOn'.mapsTo ((mem_shape t).1 hc).1).1, ((mem_shape t).1 hc).2⟩
  · obtain ⟨c, hc, rfl⟩ := t.bijOn'.surjOn ⟨ha.1, ha.2.trans hm⟩
    exact ⟨c, (mem_shape t).2 ⟨hc, ha.2⟩, rfl⟩

theorem card_shape (t : StandardYoungTableau ν) {m : ℕ} (hm : m ≤ ν.cells.card) :
    (shape t m).cells.card = m := by
  have h := bijOn_shape t hm
  have h' : (shape t m).cells.image (fun c => t.entry c.1 c.2) = Finset.Icc 1 m :=
    Finset.coe_injective ((Finset.coe_image ..).trans (h.image_eq.trans (Finset.coe_Icc 1 m).symm))
  exact (Finset.card_image_of_injOn h.injOn).symm.trans
    (by rw [h', Nat.card_Icc, Nat.add_sub_cancel])

/-- The restriction of a standard tableau to the cells with entries at most `m`. -/
def restrict (t : StandardYoungTableau ν) {m : ℕ} (hm : m ≤ ν.cells.card) :
    StandardYoungTableau (shape t m) where
  entry i j := if (i, j) ∈ shape t m then t.entry i j else 0
  row_weak' {i j₁ j₂} h h₂ := by
    rw [if_pos h₂, if_pos ((shape t m).up_left_mem le_rfl h.le h₂)]
    exact t.row_weak' h (shape_le t m h₂)
  col_strict' {i₁ i₂ j} h h₂ := by
    rw [if_pos h₂, if_pos ((shape t m).up_left_mem h.le le_rfl h₂)]
    exact t.col_strict' h (shape_le t m h₂)
  zeros' h := if_neg h
  bijOn' := by
    rw [card_shape t hm]
    exact (bijOn_shape t hm).congr fun c hc => (if_pos hc).symm

theorem restrict_entry (t : StandardYoungTableau ν) {m : ℕ} (hm : m ≤ ν.cells.card) (i j : ℕ) :
    (restrict t hm).entry i j = if (i, j) ∈ shape t m then t.entry i j else 0 :=
  rfl

/-- A diagram with one cell more has one new cell. -/
theorem exists_newCell (h : μ ≤ ν) (hc : μ.cells.card + 1 = ν.cells.card) :
    ∃ c, c ∉ μ ∧ ∀ d, d ∈ ν ↔ d = c ∨ d ∈ μ := by
  obtain ⟨c, hμ, hν⟩ := Finset.exists_eq_insert_iff.2 ⟨h, hc⟩
  exact ⟨c, hμ, fun d => by rw [← YoungDiagram.mem_cells, ← hν, Finset.mem_insert]; rfl⟩

/-- The tableau of a diagram `ν` that extends a standard tableau of a diagram `μ ≤ ν` with one cell
less: the new cell has the largest entry. -/
def extend (s : StandardYoungTableau μ) (h : μ ≤ ν) (hc : μ.cells.card + 1 = ν.cells.card) :
    StandardYoungTableau ν where
  entry i j := if (i, j) ∈ μ then s.entry i j else if (i, j) ∈ ν then ν.cells.card else 0
  row_weak' {i j₁ j₂} hj h₂ := by
    have h₁ := ν.up_left_mem le_rfl hj.le h₂
    split_ifs with h₃ h₄
    · exact s.row_weak' hj h₄
    · exact (s.bijOn'.mapsTo h₃).2.trans (by omega)
    · exact absurd (μ.up_left_mem le_rfl hj.le ‹_›) h₃
    · rfl
  col_strict' {i₁ i₂ j} hi h₂ := by
    have h₁ := ν.up_left_mem hi.le le_rfl h₂
    obtain ⟨c, -, hν⟩ := exists_newCell h hc
    split_ifs with h₃ h₄
    · exact s.col_strict' hi h₄
    · exact (s.bijOn'.mapsTo h₃).2.trans_lt (by omega)
    · exact absurd (μ.up_left_mem hi.le le_rfl ‹_›) h₃
    · exact absurd (congrArg Prod.fst ((((hν _).1 h₁).resolve_right h₃).trans
        (((hν _).1 h₂).resolve_right ‹_›).symm)) hi.ne
  zeros' {i j} h' := by rw [if_neg fun h'' => h' (h h''), if_neg h']
  bijOn' := by
    obtain ⟨c, hμ, hν⟩ := exists_newCell h hc
    have h₁ : (ν : Set (ℕ × ℕ)) = insert c (μ : Set (ℕ × ℕ)) := Set.ext hν
    have h₂ : Set.Icc 1 ν.cells.card = insert ν.cells.card (Set.Icc 1 μ.cells.card) := by
      ext a
      simp only [Set.mem_Icc, Set.mem_insert_iff]
      omega
    have h₃ := (s.bijOn'.congr (f₂ := fun c => if (c.1, c.2) ∈ μ then s.entry c.1 c.2 else
      if (c.1, c.2) ∈ ν then ν.cells.card else 0) fun d hd => (if_pos hd).symm).insert (a := c)
        (by simp only [if_neg hμ, if_pos ((hν c).2 (.inl rfl)), Set.mem_Icc]; omega)
    rw [h₁, h₂]
    simpa only [if_neg hμ, if_pos ((hν c).2 (.inl rfl))] using h₃

theorem extend_entry (s : StandardYoungTableau μ) (h : μ ≤ ν)
    (hc : μ.cells.card + 1 = ν.cells.card) (i j : ℕ) : (extend s h hc).entry i j =
      if (i, j) ∈ μ then s.entry i j else if (i, j) ∈ ν then ν.cells.card else 0 :=
  rfl

theorem shape_extend (s : StandardYoungTableau μ) (h : μ ≤ ν)
    (hc : μ.cells.card + 1 = ν.cells.card) : shape (extend s h hc) μ.cells.card = μ := by
  refine SetLike.ext fun c => ?_
  rw [mem_shape, extend_entry]
  refine ⟨fun h' => by_contra fun hμ => ?_, fun hμ => ⟨h hμ, ?_⟩⟩
  · have := h'.2
    rw [if_neg hμ, if_pos h'.1] at this
    omega
  · rw [if_pos hμ]
    exact (s.bijOn'.mapsTo hμ).2

/-- A tableau is the extension of its restriction to all entries but the largest. -/
theorem extend_restrict (t : StandardYoungTableau ν) {m : ℕ} (hm : m ≤ ν.cells.card)
    (hc : (shape t m).cells.card + 1 = ν.cells.card) :
    extend (restrict t hm) (shape_le t m) hc = t := ext fun i j => by
  by_cases hν : (i, j) ∈ ν
  · by_cases h : t.entry i j ≤ m
    · have h' : (i, j) ∈ shape t m := (mem_shape t).2 ⟨hν, h⟩
      rw [extend_entry, if_pos h', restrict_entry, if_pos h']
    · rw [extend_entry, if_neg fun h' => h ((mem_shape t).1 h').2, if_pos hν]
      have h₁ : t.entry i j ≤ ν.cells.card := (t.bijOn'.mapsTo hν).2
      rw [card_shape t hm] at hc
      omega
  · rw [(extend (restrict t hm) (shape_le t m) hc).zeros' hν, t.zeros' hν]

theorem restrict_extend_entry (s : StandardYoungTableau μ) (h : μ ≤ ν)
    (hc : μ.cells.card + 1 = ν.cells.card) (hm : μ.cells.card ≤ ν.cells.card) (i j : ℕ) :
    (restrict (extend s h hc) hm).entry i j = s.entry i j := by
  rw [restrict_entry]
  split_ifs with hμ <;> rw [shape_extend s h hc] at hμ
  · rw [extend_entry, if_pos hμ]
  · exact (s.zeros' hμ).symm

/-- The standard tableaux of a diagram `ν` with `n + 1` cells are those of the diagrams with `n`
cells in `ν`, extended by one cell. -/
def restrictEquiv (hν : ν.card = n + 1) : StandardYoungTableau ν ≃
    Σ μ : {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν}, StandardYoungTableau μ.1 where
  toFun t := ⟨⟨shape t n, card_shape t (n.le_succ.trans hν.ge), shape_le t n⟩,
    restrict t (n.le_succ.trans hν.ge)⟩
  invFun s := extend s.2 s.1.2.2 ((congrArg (· + 1) s.1.2.1).trans hν.symm)
  left_inv t := extend_restrict t (n.le_succ.trans hν.ge) _
  right_inv s := by
    obtain ⟨⟨μ, rfl, h⟩, s⟩ := s
    have key (x : Σ μ : {μ' : YoungDiagram // μ'.card = μ.card ∧ μ' ≤ ν}, StandardYoungTableau μ.1)
        (hx : x.1.1 = μ) (he : ∀ i j, x.2.entry i j = s.entry i j) : x = ⟨⟨μ, rfl, h⟩, s⟩ := by
      obtain ⟨⟨ρ, _, _⟩, t⟩ := x
      obtain rfl : ρ = μ := hx
      exact congrArg _ (ext he)
    exact key _ (shape_extend s h _) (restrict_extend_entry s h _ (Finset.card_le_card h))

/-- A Young diagram contains finitely many others. -/
theorem finite_le (ν : YoungDiagram) {p : YoungDiagram → Prop} : Finite {μ // p μ ∧ μ ≤ ν} :=
  .of_injective (fun μ => (⟨μ.1.cells, Finset.mem_powerset.2 μ.2.2⟩ : ν.cells.powerset))
    fun _ _ h => Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h))

end Published3.StandardTableau
