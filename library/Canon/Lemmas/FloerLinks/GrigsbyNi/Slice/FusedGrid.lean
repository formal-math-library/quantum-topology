/-
The designed grid of a partially closed braid word with the cut strands gathered in one column and
one row.
-/
import Canon.Lemmas.Dowlin.DesignedWeights
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.Fusion

/-!
# The fused designed grid

Close all but the first `n` strands of a braid word.  In the designed grid of the closed word
gather the left ends of the closing arcs of the positions below `n` into the first column `W` and
their top rows into the last row `V`, and let the variable of each of these left ends be minus
that of its right end.  This is a grid with blocks (`Grid.BraidGrid.fusedGrid`), the blocks taken
in any given order; it is the part of the designed grid with an axis on the states of extreme
axis grading.

## Main declarations

* `Grid.BraidGrid.keptCol`, `Grid.BraidGrid.keptRow`: the circles that are kept.
* `Grid.BraidGrid.CutVar`, `Grid.BraidGrid.cutHom`: the variables.
* `Grid.BraidGrid.fusedWeight`, `Grid.BraidGrid.fusedGrid`.
-/

open Finset Function Dowlin

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : ℕ)

/-- The columns that are kept: all but the left ends of the positions strictly between `0` and
`n`. -/
def keptCols : Finset (Fin (size w)) :=
  ((univ.filter fun k : Fin m => 0 < (k : ℕ) ∧ (k : ℕ) < n).image fun k => colIdx w (.left k))ᶜ

/-- The rows that are kept: all but the top rows of the positions below `n - 1`. -/
def keptRows : Finset (Fin (size w)) :=
  ((univ.filter fun k : Fin m => (k : ℕ) + 1 < n).image fun k => rowIdx w (.top k))ᶜ

variable {n} (hn : 0 < n) (hnm : n ≤ m)

include hn hnm

/-- The number of kept columns. -/
theorem card_keptCols : (keptCols w n).card = size w - n + 1 := by
  have h : (univ.filter fun k : Fin m => 0 < (k : ℕ) ∧ (k : ℕ) < n).card = n - 1 := by
    rw [card_eq_of_equiv_fin (n := n - 1)]
    exact
      { toFun := fun k => ⟨(k : Fin m) - 1, by have := (mem_filter.1 k.2).2; omega⟩
        invFun := fun i => ⟨⟨i + 1, by omega⟩, mem_filter.2 ⟨mem_univ _, by simp; omega⟩⟩
        left_inv := fun k => by
          have := (mem_filter.1 k.2).2
          exact Subtype.ext (Fin.ext (by simp; omega))
        right_inv := fun i => Fin.ext (by simp) }
  have hm : m ≤ size w := by unfold size; omega
  rw [keptCols, card_compl, card_image_of_injective _
    (fun a b h => Col.left.inj ((colIdx w).injective h)), h, Fintype.card_fin]
  omega

/-- The number of kept rows. -/
theorem card_keptRows : (keptRows w n).card = size w - n + 1 := by
  have h : (univ.filter fun k : Fin m => (k : ℕ) + 1 < n).card = n - 1 := by
    rw [card_eq_of_equiv_fin (n := n - 1)]
    exact
      { toFun := fun k => ⟨(k : Fin m), by have := (mem_filter.1 k.2).2; omega⟩
        invFun := fun i => ⟨⟨i, by omega⟩, mem_filter.2 ⟨mem_univ _, by simp; omega⟩⟩
        left_inv := fun k => rfl
        right_inv := fun i => rfl }
  have hm : m ≤ size w := by unfold size; omega
  rw [keptRows, card_compl, card_image_of_injective _
    (fun a b h => Row.top.inj ((rowIdx w).injective h)), h, Fintype.card_fin]
  omega

/-- The kept columns, from the left. -/
def keptCol : Fin (size w - n + 1) ↪o Fin (size w) :=
  (keptCols w n).orderEmbOfFin (card_keptCols w hn hnm)

/-- The kept rows, from below. -/
def keptRow : Fin (size w - n + 1) ↪o Fin (size w) :=
  (keptRows w n).orderEmbOfFin (card_keptRows w hn hnm)

/-- A kept column. -/
theorem mem_range_keptCol {c : Col w} :
    colIdx w c ∈ Set.range (keptCol w hn hnm) ↔
      ∀ k : Fin m, c = .left k → (k : ℕ) = 0 ∨ n ≤ k := by
  rw [keptCol, range_orderEmbOfFin, mem_coe, keptCols]
  simp only [mem_compl, mem_image, mem_filter, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq,
    not_exists, not_and]
  constructor
  · intro h k hk
    by_contra hne
    exact h k (by omega) hk.symm
  · intro h k hk hkc
    have := h k hkc.symm
    omega

/-- A kept row. -/
theorem mem_range_keptRow {x : Row w} :
    rowIdx w x ∈ Set.range (keptRow w hn hnm) ↔
      ∀ k : Fin m, x = .top k → n ≤ (k : ℕ) + 1 := by
  rw [keptRow, range_orderEmbOfFin, mem_coe, keptRows]
  simp only [mem_compl, mem_image, mem_filter, mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq,
    not_exists, not_and]
  constructor
  · intro h k hk
    by_contra hne
    exact h k (by omega) hk.symm
  · intro h k hk hkc
    have := h k hkc.symm
    omega

/-- The kept column that a column is merged into: itself, or the left end of position `0`. -/
theorem keptCol_fuseIndex (c : Col w) :
    keptCol w hn hnm (fuseIndex (keptCol w hn hnm) (colIdx w c)) =
      if colIdx w c ∈ Set.range (keptCol w hn hnm) then colIdx w c
        else colIdx w (.left ⟨0, lt_of_lt_of_le hn hnm⟩) := by
  split_ifs with hc
  · obtain ⟨i, hi⟩ := hc
    rw [← hi, fuseIndex_apply]
  · rw [mem_range_keptCol] at hc
    simp only [not_forall, not_or, not_le] at hc
    obtain ⟨k, rfl, hk0, hkn⟩ := hc
    obtain ⟨i₀, hi₀⟩ := (mem_range_keptCol w hn hnm (c := .left ⟨0, lt_of_lt_of_le hn hnm⟩)).2
      fun k' h => Or.inl (congrArg Fin.val (Col.left.inj h)).symm
    have hle : keptCol w hn hnm i₀ ≤ colIdx w (.left k) := by
      rw [hi₀, (colIdx w).le_iff_le, le_iff_lt_or_eq, col_lt_iff, colKey, colKey,
        Prod.Lex.toLex_lt_toLex]
      exact Or.inl (Or.inr ⟨rfl, Nat.pos_of_ne_zero hk0⟩)
    have h0 := (keptCol w hn hnm).monotone (Fin.zero_le i₀)
    set j := fuseIndex (keptCol w hn hnm) (colIdx w (.left k))
    have hj := le_iff_le_fuseIndex (keptCol w hn hnm) (h0.trans hle)
    have hjk : keptCol w hn hnm j ≤ colIdx w (.left k) := (hj j).2 le_rfl
    have hij : i₀ ≤ j := (hj i₀).1 hle
    obtain ⟨c', hc'⟩ := (colIdx w).surjective (keptCol w hn hnm j)
    have hkept := (mem_range_keptCol w hn hnm (c := c')).1 ⟨j, hc'.symm⟩
    rw [← hc', (colIdx w).le_iff_le, le_iff_lt_or_eq, col_lt_iff] at hjk
    have hge := (keptCol w hn hnm).monotone hij
    rw [hi₀, ← hc', (colIdx w).le_iff_le, le_iff_lt_or_eq, col_lt_iff] at hge
    rw [← hc']
    congr 1
    rcases c' with k' | ⟨t, k'⟩ | ⟨t, e⟩ | k' <;>
      simp only [colKey, Prod.Lex.toLex_lt_toLex, reduceCtorEq, or_false, false_and, Col.left.injEq,
        Fin.ext_iff] at hjk hge ⊢
    · have := hkept k' rfl
      omega
    all_goals omega

/-- The kept row that a row is merged into: itself, or the top row of position `n - 1`. -/
theorem keptRow_fuseIndex (x : Row w) :
    keptRow w hn hnm (fuseIndex (keptRow w hn hnm) (rowIdx w x)) =
      if rowIdx w x ∈ Set.range (keptRow w hn hnm) then rowIdx w x
        else rowIdx w (.top ⟨n - 1, by omega⟩) := by
  split_ifs with hx
  · obtain ⟨i, hi⟩ := hx
    rw [← hi, fuseIndex_apply]
  · rw [mem_range_keptRow] at hx
    simp only [not_forall, not_le] at hx
    obtain ⟨k, rfl, hkn⟩ := hx
    obtain ⟨i₀, hi₀⟩ := (mem_range_keptRow w hn hnm (x := .top ⟨n - 1, by omega⟩)).2
      fun k' h => by
        have := congrArg Fin.val (Row.top.inj h)
        simp only at this
        omega
    have hk := k.isLt
    have hle : keptRow w hn hnm i₀ ≤ rowIdx w (.top k) := by
      rw [hi₀, (rowIdx w).le_iff_le, le_iff_lt_or_eq, row_lt_iff, rowKey, rowKey,
        Prod.Lex.toLex_lt_toLex]
      exact Or.inl (Or.inr ⟨rfl, by simp only; omega⟩)
    have h0 := (keptRow w hn hnm).monotone (Fin.zero_le i₀)
    set j := fuseIndex (keptRow w hn hnm) (rowIdx w (.top k))
    have hj := le_iff_le_fuseIndex (keptRow w hn hnm) (h0.trans hle)
    have hjk : keptRow w hn hnm j ≤ rowIdx w (.top k) := (hj j).2 le_rfl
    have hij : i₀ ≤ j := (hj i₀).1 hle
    obtain ⟨x', hx'⟩ := (rowIdx w).surjective (keptRow w hn hnm j)
    have hkept := (mem_range_keptRow w hn hnm (x := x')).1 ⟨j, hx'.symm⟩
    rw [← hx', (rowIdx w).le_iff_le, le_iff_lt_or_eq, row_lt_iff] at hjk
    have hge := (keptRow w hn hnm).monotone hij
    rw [hi₀, ← hx', (rowIdx w).le_iff_le, le_iff_lt_or_eq, row_lt_iff] at hge
    rw [← hx']
    congr 1
    rcases x' with k' | ⟨k', t⟩ | ⟨t, u⟩ <;>
      simp only [rowKey, Prod.Lex.toLex_lt_toLex, reduceCtorEq, or_false, Row.top.injEq,
        Fin.ext_iff] at hjk hge ⊢
    · have := hkept k' rfl
      have := k'.isLt
      omega
    · have := k'.isLt
      omega
    · have := (hi w t).isLt
      simp only [hi] at this
      omega

omit hn hnm in
/-- Neighbouring kept columns stay neighbours. -/
theorem val_fuseIndex_of_succ {N q : ℕ} (ι : Fin (q + 1) ↪o Fin N) {c c' : Fin N}
    (hc : c ∈ Set.range ι) (hc' : c' ∈ Set.range ι) (h : (c' : ℕ) = c + 1) :
    (fuseIndex ι c' : ℕ) = fuseIndex ι c + 1 := by
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨i', rfl⟩ := hc'
  rw [fuseIndex_apply, fuseIndex_apply]
  have hlt : i < i' := ι.lt_iff_lt.1 (Fin.lt_def.2 (by omega))
  by_contra hne
  have hi1 : (i : ℕ) + 1 < q + 1 := by have := i'.isLt; omega
  have h1 : ι i < ι ⟨i + 1, hi1⟩ := ι.lt_iff_lt.2 (Fin.lt_def.2 (by simp))
  have h2 : ι ⟨i + 1, hi1⟩ < ι i' := ι.lt_iff_lt.2 (Fin.lt_def.2 (by simp; omega))
  simp only [Fin.lt_def] at h1 h2
  omega

omit hn hnm

/-- The variables of the fused grid: all but the left ends of the positions below `n`. -/
abbrev CutVar (n : ℕ) : Type := {i : Fin (size w) // ∀ k : Fin m, (k : ℕ) < n → i ≠ colIdx w (.left k)}

/-- The variable of a left end below `n` becomes minus that of its right end. -/
noncomputable def cutHom (n : ℕ) :
    MvPolynomial (Fin (size w)) ℚ →ₐ[ℚ] MvPolynomial (CutVar w n) ℚ :=
  MvPolynomial.aeval fun i =>
    if h : ∀ k : Fin m, (k : ℕ) < n → i ≠ colIdx w (.left k) then MvPolynomial.X ⟨i, h⟩
    else match (colIdx w).symm i with
      | .left k => -MvPolynomial.X ⟨colIdx w (.right k), fun _ _ e => by simp at e⟩
      | _ => 0

/-- A variable that is kept. -/
theorem cutHom_X {n : ℕ} (i : CutVar w n) : cutHom w n (MvPolynomial.X i.1) = MvPolynomial.X i := by
  rw [cutHom, MvPolynomial.aeval_X, dif_pos i.2]

/-- A variable of a left end below `n`. -/
theorem cutHom_X_left {n : ℕ} {k : Fin m} (hk : (k : ℕ) < n) :
    cutHom w n (MvPolynomial.X (colIdx w (.left k))) =
      -MvPolynomial.X ⟨colIdx w (.right k), fun _ _ e => by simp at e⟩ := by
  rw [cutHom, MvPolynomial.aeval_X, dif_neg fun h => h k hk rfl, OrderIso.symm_apply_apply]

/-- The weights of the fused grid. -/
noncomputable def fusedWeight :
    Fin (size w - n + 1) × Fin (size w - n + 1) → MvPolynomial (CutVar w n) ℚ :=
  fuseWeight (keptCol w hn hnm) (keptRow w hn hnm) (cutHom w n ∘ outsideWeight w ℚ)

/-- The point of the block of a letter in the fused grid. -/
def fusedPoint (t : Fin w.length) : Fin (size w - n + 1) × Fin (size w - n + 1) :=
  (fuseIndex (keptCol w hn hnm) (colE w t), fuseIndex (keptRow w hn hnm) (rowN w t))

include hn hnm

/-- The column of a block is the only one merged into it. -/
theorem eq_of_fuseIndex_eq_exit {i : Fin (size w)} {t : Fin w.length} {e : Bool}
    (h : fuseIndex (keptCol w hn hnm) i = fuseIndex (keptCol w hn hnm) (colIdx w (.exit t e))) :
    i = colIdx w (.exit t e) := by
  obtain ⟨c, rfl⟩ := (colIdx w).surjective i
  have h' := congrArg (keptCol w hn hnm) h
  rw [keptCol_fuseIndex w hn hnm c, keptCol_fuseIndex w hn hnm (.exit t e),
    if_pos ((mem_range_keptCol w hn hnm (c := .exit t e)).2 fun _ h => nomatch h)] at h'
  split_ifs at h'
  · exact h'
  · simp at h'

/-- The row of a block is the only one merged into it. -/
theorem eq_of_fuseIndex_eq_block {i : Fin (size w)} {t : Fin w.length} {u : Bool}
    (h : fuseIndex (keptRow w hn hnm) i = fuseIndex (keptRow w hn hnm) (rowIdx w (.block t u))) :
    i = rowIdx w (.block t u) := by
  obtain ⟨c, rfl⟩ := (rowIdx w).surjective i
  have h' := congrArg (keptRow w hn hnm) h
  rw [keptRow_fuseIndex w hn hnm c, keptRow_fuseIndex w hn hnm (.block t u),
    if_pos ((mem_range_keptRow w hn hnm (x := .block t u)).2 fun _ h => nomatch h)] at h'
  split_ifs at h'
  · exact h'
  · simp at h'

/-- The left column of a block in the fused grid. -/
theorem predCircle_fusedPoint_fst (t : Fin w.length) :
    predCircle (fusedPoint w hn hnm t).1 = fuseIndex (keptCol w hn hnm) (colW w t) :=
  predCircle_eq_of_val_succ (val_fuseIndex_of_succ _
    ((mem_range_keptCol w hn hnm).2 fun _ h => by simp at h)
    ((mem_range_keptCol w hn hnm).2 fun _ h => by simp at h) (colE_val w t))

/-- The lower row of a block in the fused grid. -/
theorem predCircle_fusedPoint_snd (t : Fin w.length) :
    predCircle (fusedPoint w hn hnm t).2 = fuseIndex (keptRow w hn hnm) (rowS w t) :=
  predCircle_eq_of_val_succ (val_fuseIndex_of_succ _
    ((mem_range_keptRow w hn hnm).2 fun _ h => by simp at h)
    ((mem_range_keptRow w hn hnm).2 fun _ h => by simp at h) (rowN_val w t))

omit hn hnm

/-- **The fused designed grid**, the blocks taken in the order `o`. -/
noncomputable def fusedGrid (o : Equiv.Perm (Fin w.length)) :
    BlockGrid (MvPolynomial (CutVar w n) ℚ) (size w - n + 1) w.length where
  point i := fusedPoint w hn hnm (o i)
  weight := fusedWeight w hn hnm
  two_le := by unfold size; omega
  rows_disjoint i j hij := disjoint_left.2 fun y hy hy' => by
    obtain ⟨u, hu⟩ : ∃ u, y = fuseIndex (keptRow w hn hnm) (rowIdx w (.block (o i) u)) := by
      rcases mem_insert.1 hy with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, (mem_singleton.1 h).trans (predCircle_fusedPoint_snd w hn hnm _)⟩
    obtain ⟨u', hu'⟩ : ∃ u, y = fuseIndex (keptRow w hn hnm) (rowIdx w (.block (o j) u)) := by
      rcases mem_insert.1 hy' with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, (mem_singleton.1 h).trans (predCircle_fusedPoint_snd w hn hnm _)⟩
    have h := (rowIdx w).injective (eq_of_fuseIndex_eq_block w hn hnm (hu.symm.trans hu'))
    exact hij (o.injective (Row.block.inj h).1)
  cols_disjoint i j hij := disjoint_left.2 fun y hy hy' => by
    obtain ⟨u, hu⟩ : ∃ u, y = fuseIndex (keptCol w hn hnm) (colIdx w (.exit (o i) u)) := by
      rcases mem_insert.1 hy with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, (mem_singleton.1 h).trans (predCircle_fusedPoint_fst w hn hnm _)⟩
    obtain ⟨u', hu'⟩ : ∃ u, y = fuseIndex (keptCol w hn hnm) (colIdx w (.exit (o j) u)) := by
      rcases mem_insert.1 hy' with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, (mem_singleton.1 h).trans (predCircle_fusedPoint_fst w hn hnm _)⟩
    have h := (colIdx w).injective (eq_of_fuseIndex_eq_exit w hn hnm (hu.symm.trans hu'))
    exact hij (o.injective (Col.exit.inj h).1)
  weight_block i := by
    funext p
    unfold offBlock
    split_ifs with hp
    · refine Eq.symm ?_
      obtain ⟨e, u, rfl⟩ : ∃ e u, p = (fuseIndex (keptCol w hn hnm) (colIdx w (.exit (o i) e)),
          fuseIndex (keptRow w hn hnm) (rowIdx w (.block (o i) u))) := by
        simp only [mem_insert, mem_singleton, predCircle_fusedPoint_fst,
          predCircle_fusedPoint_snd] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨true, true, rfl⟩
        · exact ⟨false, false, rfl⟩
        · exact ⟨false, true, rfl⟩
        · exact ⟨true, false, rfl⟩
      refine prod_eq_one fun z hz => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
      rw [show z = (colIdx w (.exit (o i) e), rowIdx w (.block (o i) u)) from
        Prod.ext (eq_of_fuseIndex_eq_exit w hn hnm h1) (eq_of_fuseIndex_eq_block w hn hnm h2),
        comp_apply, outsideWeight_of_mem w ℚ ((mem_pointCols_blockPoint w).2 ⟨e, rfl⟩)
          ((mem_pointRows_blockPoint w).2 ⟨u, rfl⟩), map_one]
    · rfl

end Grid.BraidGrid
