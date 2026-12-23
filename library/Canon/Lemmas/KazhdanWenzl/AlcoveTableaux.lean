/-
Paths of alcove labels as standard tableaux.
-/
import Canon.Lemmas.KazhdanWenzl.AlcovePath
import Canon.Lemmas.Young.AlcovePath
import Canon.Lemmas.Young.AlcoveResidues

/-!
# Paths of alcove labels and standard tableaux

A path of alcove labels from the empty diagram to a label `μ` of level `m` is a standard tableau
of shape `μ` with `m` cells all of whose initial segments have alcove shapes: the cell added at
the `j`-th step holds the entry `j`.

* `KazhdanWenzl.Alc.pathStd_succ`, `KazhdanWenzl.Alc.pathStd_box_last`: the tableau
  `KazhdanWenzl.Alc.pathStd` of a path with one more step is the tableau of the path with the
  new cell added, and its last cell is the cell added at the last step.
* `KazhdanWenzl.Alc.isAlcovePath_pathStd`, `pathStd_injective`: the paths of
  alcove labels of level `m` correspond to the alcove paths with `m` cells.
* `KazhdanWenzl.Alc.exists_edge_edge_of_ne`: two different predecessors of an alcove label have
  a common predecessor.
* `KazhdanWenzl.Alc.pathStd_swap`: the tableaux of two paths through two different predecessors
  of a label that agree before the last two steps are exchanged by the exchange of the last two
  entries, and the contents of the last two cells differ by at least `2` and at most `l - 2`.
-/

namespace KazhdanWenzl

open YoungDiagram

namespace Alc

variable {n l : ℕ}

/-- The diagram of an alcove label is an alcove diagram for `n` rows and the level `l - n`. -/
theorem isAlcove {m : ℕ} (μ : Alc n l m) : IsAlcove n (l - n) μ.1.1 :=
  ⟨μ.1.2.2, μ.2⟩

/-- The alcove label of an alcove diagram with `m` cells. -/
def ofIsAlcove {m : ℕ} {μ : YoungDiagram} (h : IsAlcove n (l - n) μ) (hc : μ.card = m) :
    Alc n l m :=
  ⟨⟨μ, hc, h.1⟩, h.2⟩

@[simp]
theorem ofIsAlcove_val {m : ℕ} {μ : YoungDiagram} (h : IsAlcove n (l - n) μ) (hc : μ.card = m) :
    (ofIsAlcove h hc).1.1 = μ :=
  rfl

/-- An edge of alcove labels is a cover of Young diagrams. -/
theorem covBy_of_edge {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : edge n l m μ ν) :
    μ.1.1 ⋖ ν.1.1 :=
  covBy_iff.2 ⟨h, by rw [ν.1.2.1, μ.1.2.1]⟩

/-- A cover of the diagrams of two alcove labels is an edge. -/
theorem edge_of_covBy {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : μ.1.1 ⋖ ν.1.1) :
    edge n l m μ ν :=
  h.le

theorem covBy_of_shape_eq {m : ℕ} {T : Std m} {μ : Alc n l m} {ν : Alc n l (m + 1)}
    (e : T.shape = μ.1.1) (h : edge n l m μ ν) : T.shape ⋖ ν.1.1 :=
  e ▸ covBy_of_edge h

/-- The tableau of a path with one more step is the tableau of the path with the new cell
added. -/
theorem pathStd_succ {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : edge n l m μ ν)
    (s : PieriPath (edge n l) m μ) :
    pathStd n l (μ := ν) ⟨⟨μ, h⟩, s⟩ =
      (pathStd n l s).snoc (covBy_of_shape_eq (shape_pathStd n l s) h) :=
  rfl

/-- The last cell of the tableau of a path is the cell added at its last step. -/
theorem pathStd_box_last {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : edge n l m μ ν)
    (s : PieriPath (edge n l) m μ) :
    (pathStd n l (μ := ν) ⟨⟨μ, h⟩, s⟩).box (Fin.last m) = newCell (covBy_of_edge h) := by
  rw [pathStd_succ, Std.snoc_box_last]
  refine eq_newCell (covBy_of_edge h) (newCell_mem _) ?_
  rw [← shape_pathStd n l s]
  exact newCell_notMem _

/-- The tableau of a path of alcove labels is an alcove path. -/
theorem isAlcovePath_pathStd : ∀ {m : ℕ} {μ : Alc n l m} (s : PieriPath (edge n l) m μ),
    (pathStd n l s).IsAlcovePath n (l - n)
  | 0, _, _ => trivial
  | m + 1, ν, ⟨⟨μ, h⟩, s⟩ => by
    rw [pathStd_succ, Std.isAlcovePath_snoc]
    exact ⟨ν.isAlcove, isAlcovePath_pathStd s⟩

/-- Different paths of alcove labels, to the same label or not, have different tableaux. -/
theorem pathStd_injective : ∀ (m : ℕ) (a b : Σ μ : Alc n l m, PieriPath (edge n l) m μ),
    pathStd n l a.2 = pathStd n l b.2 → a = b
  | 0, ⟨μ, s⟩, ⟨μ', s'⟩, _ => by
    have h1 : μ = μ' :=
      ext ((eq_bot_of_card_eq_zero μ.1.2.1).trans (eq_bot_of_card_eq_zero μ'.1.2.1).symm)
    subst h1
    rfl
  | m + 1, ⟨ν, ⟨⟨μ, h⟩, s⟩⟩, ⟨ν', ⟨⟨μ', h'⟩, s'⟩⟩, e => by
    have h1 : ν = ν' := ext (by
      have := congrArg Std.shape e
      rwa [shape_pathStd, shape_pathStd] at this)
    subst h1
    have h2 : pathStd n l s = pathStd n l s' := by
      have := congrArg Std.trunc e
      rwa [trunc_pathStd, trunc_pathStd] at this
    have h3 := pathStd_injective m ⟨μ, s⟩ ⟨μ', s'⟩ h2
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
    rw [eq_of_heq h4]

/-- Two different predecessors of an alcove label have a common predecessor: their
intersection. -/
theorem exists_edge_edge_of_ne {m : ℕ} {μ₁ μ₂ : Alc n l (m + 1)} {ν : Alc n l (m + 2)}
    (h₁ : edge n l (m + 1) μ₁ ν) (h₂ : edge n l (m + 1) μ₂ ν) (hne : μ₁ ≠ μ₂) :
    ∃ κ : Alc n l m, edge n l m κ μ₁ ∧ edge n l m κ μ₂ := by
  have hlt : μ₁.1.1 < μ₁.1.1 ⊔ μ₂.1.1 := by
    refine lt_of_le_of_ne le_sup_left fun e => hne ?_
    have h3 : μ₂.1.1 ≤ μ₁.1.1 := by
      rw [e]
      exact le_sup_right
    exact (ext (eq_of_le_of_card_le h3 (by rw [μ₁.1.2.1, μ₂.1.2.1]))).symm
  have h4 : (μ₁.1.1 ⊔ μ₂.1.1).card ≤ m + 2 := by
    have h5 : μ₁.1.1 ⊔ μ₂.1.1 ≤ ν.1.1 := sup_le h₁ h₂
    have h6 := Finset.card_le_card (cells_subset_iff.2 h5)
    have h7 : ν.1.1.cells.card = m + 2 := ν.1.2.1
    change (μ₁.1.1 ⊔ μ₂.1.1).cells.card ≤ m + 2
    omega
  have h8 := card_lt_card_of_lt hlt
  have h9 := card_sup_add_card_inf μ₁.1.1 μ₂.1.1
  rw [μ₁.1.2.1] at h8
  rw [μ₁.1.2.1, μ₂.1.2.1] at h9
  exact ⟨ofIsAlcove (μ₁.isAlcove.inf μ₂.isAlcove) (by omega), inf_le_left, inf_le_right⟩

/-- The tableaux of two paths through two different predecessors `μ₁`, `μ₂` of a label that
agree before the last two steps are exchanged by the exchange of their last two entries, and
the contents of their last two cells differ by at most `l - 2`. -/
theorem pathStd_swap (hn : 2 ≤ n) (hl : n ≤ l) {m : ℕ} {μ₁ μ₂ : Alc n l (m + 1)}
    {ν : Alc n l (m + 2)} (h₁ : edge n l (m + 1) μ₁ ν) (h₂ : edge n l (m + 1) μ₂ ν)
    (hne : μ₁ ≠ μ₂) (s₁ : PieriPath (edge n l) (m + 1) μ₁) (s₂ : PieriPath (edge n l) (m + 1) μ₂)
    (htr : (pathStd n l s₁).trunc = (pathStd n l s₂).trunc) :
    ∃ hd : 2 ≤ |(pathStd n l (μ := ν) ⟨⟨μ₁, h₁⟩, s₁⟩).content ⟨m + 1, by omega⟩ -
        (pathStd n l (μ := ν) ⟨⟨μ₁, h₁⟩, s₁⟩).content ⟨m, by omega⟩|,
      pathStd n l (μ := ν) ⟨⟨μ₂, h₂⟩, s₂⟩ =
          (pathStd n l (μ := ν) ⟨⟨μ₁, h₁⟩, s₁⟩).swap ⟨m, by omega⟩ (by simp) hd ∧
        |(pathStd n l (μ := ν) ⟨⟨μ₁, h₁⟩, s₁⟩).content ⟨m + 1, by omega⟩ -
          (pathStd n l (μ := ν) ⟨⟨μ₁, h₁⟩, s₁⟩).content ⟨m, by omega⟩| ≤ (l : ℤ) - 2 := by
  obtain ⟨hd, e⟩ := Std.exists_swap_eq_of_trunc_trunc_eq
    (T := pathStd n l (μ := ν) ⟨⟨μ₁, h₁⟩, s₁⟩) (T' := pathStd n l (μ := ν) ⟨⟨μ₂, h₂⟩, s₂⟩)
    (by rw [trunc_pathStd, trunc_pathStd]; exact htr)
    ((shape_pathStd n l _).trans (shape_pathStd n l _).symm)
    (by
      rw [trunc_pathStd, trunc_pathStd, shape_pathStd, shape_pathStd]
      exact fun e => hne (ext e))
  refine ⟨hd, e, ?_⟩
  have h3 := (isAlcovePath_pathStd (μ := ν) ⟨⟨μ₁, h₁⟩, s₁⟩).abs_content_sub_le_last hn hd
    (e ▸ isAlcovePath_pathStd (μ := ν) ⟨⟨μ₂, h₂⟩, s₂⟩)
  have h4 : ((l - n : ℕ) : ℤ) = (l : ℤ) - n := Nat.cast_sub hl
  rw [h4] at h3
  linarith

end Alc

end KazhdanWenzl
