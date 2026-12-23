/-
The lines and marked cells of a merged designed grid whose cut lines are gathered.
-/
import Canon.Lemmas.Dowlin.DesignedRelations
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedModel
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedGrid

/-!
# Lines and marks of a gathered merged grid

In a designed grid of the oriented smoothing with blocks deleted the two rows of a deleted block
are merged into one, as are its two columns, and every column has a marked cell in the row of
its `O`.  If moreover the left ends below `n` are the first columns and their top rows the last
rows, gathering these columns and rows gives a winged grid of degrees
(`Grid.BraidGrid.IsCutVertex.isWinged`).

## Main declarations

* `Grid.BraidGrid.IsMergedVertex.row_block_eq`, `Grid.BraidGrid.IsMergedVertex.col_exit_eq`,
  `Grid.BraidGrid.IsMergedVertex.pos_O`.
* `Grid.BraidGrid.IsCutVertex`, `Grid.BraidGrid.cutDegree`, `Grid.BraidGrid.IsCutVertex.isWinged`.
-/

open Finset Function MvPolynomial Dowlin

namespace Grid.BraidGrid

/-- A map onto a set that is smaller by one point for each of some pairs, injective away from the
pairs and separating different pairs, takes one value on each pair. -/
theorem apply_pair_eq {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : α → β) (s : Finset ι) (p : ι → Bool → α)
    (hp : ∀ t t' u u', p t u = p t' u' → t = t' ∧ u = u')
    (hcard : Fintype.card α = Fintype.card β + s.card)
    (hone : ∀ a a', (∀ t ∈ s, ∀ u, a ≠ p t u) → ρ a' = ρ a → a' = a)
    (hsep : ∀ t ∈ s, ∀ t' ∈ s, ∀ u u', ρ (p t u) = ρ (p t' u') → t = t')
    {t : ι} (ht : t ∈ s) (u u' : Bool) : ρ (p t u) = ρ (p t u') := by
  classical
  suffices H : ρ (p t true) = ρ (p t false) by cases u <;> cases u' <;> simp [H]
  set A := (s.image fun t => p t true)ᶜ with hA
  have hmem : ∀ a ∈ A, (∀ t ∈ s, ∀ u, a ≠ p t u) ∨ ∃ t ∈ s, a = p t false := by
    intro a ha
    by_contra h
    push Not at h
    obtain ⟨⟨t, ht, u, hu⟩, hf⟩ := h
    cases u
    · exact hf t ht hu
    · exact mem_compl.1 ha (mem_image.2 ⟨t, ht, hu.symm⟩)
  have hinj : Set.InjOn ρ A := by
    intro a ha a' ha' e
    rcases hmem a ha with h | ⟨t, ht, rfl⟩
    · exact (hone a a' h e.symm).symm
    rcases hmem a' ha' with h' | ⟨t', ht', rfl⟩
    · exact hone a' _ h' e
    · rw [hsep t ht t' ht' false false e]
  have hcardA : (A.image ρ).card = Fintype.card β := by
    rw [card_image_of_injOn hinj, hA, card_compl,
      card_image_of_injective _ fun t t' e => (hp _ _ _ _ e).1, hcard, Nat.add_sub_cancel_right]
  obtain ⟨a, ha, e⟩ := mem_image.1
    ((eq_univ_of_card _ hcardA).symm ▸ mem_univ (ρ (p t true)) : ρ (p t true) ∈ A.image ρ)
  rcases hmem a ha with h | ⟨t', ht', rfl⟩
  · exact absurd (mem_image.2 ⟨t, ht, hone a _ h e.symm⟩) (mem_compl.1 ha)
  · rw [← e, hsep t' ht' t ht false true e]

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {ts : List (Fin w.length)} {N : ℕ}
  {W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ} {d : Fin N × Fin N → ℕ}
  {col row : Fin (size w) → Fin N}

variable (w) in
/-- The row of the `O` of a column. -/
theorem symm_O_rowIdx (r : Fin w.length → Bool) (x : Row w) :
    (diagram w r).O.symm (rowIdx w x) = colIdx w (colO w x) := by
  rw [Equiv.symm_apply_eq, diagram_O, rowO_colO]

/-- A line that is not a row of a block lies at no deleted block. -/
theorem rowIdx_notMem_of_ne (ts : List (Fin w.length)) {x : Row w}
    (h : ∀ t u, x ≠ .block t u) : ∀ t ∈ ts, rowIdx w x ∉ pointRows (blockPoint w t) :=
  fun t _ ht => by
    obtain ⟨u, hu⟩ := (mem_pointRows_blockPoint w).1 ht
    exact h t u ((rowIdx w).injective hu)

/-- A line that is not a column of a block lies at no deleted block. -/
theorem colIdx_notMem_of_ne (ts : List (Fin w.length)) {c : Col w}
    (h : ∀ t e, c ≠ .exit t e) : ∀ t ∈ ts, colIdx w c ∉ pointCols (blockPoint w t) :=
  fun t _ ht => by
    obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 ht
    exact h t e ((colIdx w).injective he)

namespace IsMergedVertex

/-- A variable divides another only if they are equal. -/
theorem eq_of_X_dvd_X {i j : Fin (size w)}
    (h : (MvPolynomial.X i : MvPolynomial (Fin (size w)) ℚ) ∣ MvPolynomial.X j) : i = j :=
  MvPolynomial.X_dvd_X.1 h

/-- A variable does not divide twice a product of two others. -/
theorem eq_or_eq_of_X_dvd {i a b : Fin (size w)}
    (h : (MvPolynomial.X i : MvPolynomial (Fin (size w)) ℚ) ∣
      -2 * (MvPolynomial.X a * MvPolynomial.X b)) : i = a ∨ i = b := by
  have h2 : IsUnit (-2 : MvPolynomial (Fin (size w)) ℚ) := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_neg]
    exact (Ne.isUnit (by norm_num)).map MvPolynomial.C
  exact ((MvPolynomial.X_prime (i := i)).dvd_mul.1 ((h2.dvd_mul_left).1 h)).imp
    eq_of_X_dvd_X eq_of_X_dvd_X

/-- A variable that divides a sum of two is none of them unless they are equal. -/
theorem eq_of_X_dvd_add {i a b : Fin (size w)}
    (h : (MvPolynomial.X i : MvPolynomial (Fin (size w)) ℚ) ∣
      MvPolynomial.X a + MvPolynomial.X b) : a = i ∧ b = i := by
  have key : ∀ v : Fin (size w) → ℚ, v i = 0 → v a + v b = 0 := fun v hv => by
    obtain ⟨c, hc⟩ := h
    simpa [hv] using congrArg (MvPolynomial.eval v) hc
  have h1 := key (fun j => if j = i then 0 else 1) (if_pos rfl)
  by_contra hne
  rw [not_and_or] at hne
  split_ifs at h1 <;> simp_all

variable (h : IsMergedVertex w ts W d col row)

include h

/-- The rows of different deleted blocks are not merged. -/
theorem row_block_inj {t t' : Fin w.length} (ht : t ∈ ts) (ht' : t' ∈ ts) {u u' : Bool}
    (e : row (rowIdx w (.block t u)) = row (rowIdx w (.block t' u'))) : t = t' := by
  have hp := h.row_prod_deleted t ht u
  rw [e, h.row_prod_deleted t' ht' u'] at hp
  rcases eq_or_eq_of_X_dvd (i := colIdx w (.step t (lo w t)))
    (hp.symm ▸ (dvd_mul_right _ _).mul_left _) with e' | e' <;>
    exact (Col.step.inj ((colIdx w).injective e')).1

/-- The columns of different deleted blocks are not merged. -/
theorem col_exit_inj {t t' : Fin w.length} (ht : t ∈ ts) (ht' : t' ∈ ts) {e e' : Bool}
    (he : col (colIdx w (.exit t e)) = col (colIdx w (.exit t' e'))) : t = t' := by
  have hp := h.col_prod_deleted t ht e
  rw [he, h.col_prod_deleted t' ht' e'] at hp
  rcases eq_or_eq_of_X_dvd (i := colW w t)
    (hp.symm ▸ (dvd_mul_right _ _).mul_left _) with e'' | e'' <;>
    exact (Col.exit.inj ((colIdx w).injective e'')).1

/-- **The two rows of a deleted block are merged.** -/
theorem row_block_eq {t : Fin w.length} (ht : t ∈ ts) (u u' : Bool) :
    row (rowIdx w (.block t u)) = row (rowIdx w (.block t u')) :=
  apply_pair_eq row ts.toFinset (fun t u => rowIdx w (.block t u))
    (fun _ _ _ _ e => by simpa using e)
    (by rw [Fintype.card_fin, Fintype.card_fin, List.toFinset_card_of_nodup h.nodup,
      h.add_length])
    (fun y y' hy e => h.row_inj y y' (fun s hs hm => by
      obtain ⟨v, hv⟩ := (mem_pointRows_blockPoint w).1 hm
      exact hy s (List.mem_toFinset.2 hs) v hv) e)
    (fun _ hs _ hs' _ _ => h.row_block_inj (List.mem_toFinset.1 hs) (List.mem_toFinset.1 hs'))
    (List.mem_toFinset.2 ht) u u'

/-- **The two columns of a deleted block are merged.** -/
theorem col_exit_eq {t : Fin w.length} (ht : t ∈ ts) (e e' : Bool) :
    col (colIdx w (.exit t e)) = col (colIdx w (.exit t e')) :=
  apply_pair_eq col ts.toFinset (fun t e => colIdx w (.exit t e))
    (fun _ _ _ _ he => by simpa using he)
    (by rw [Fintype.card_fin, Fintype.card_fin, List.toFinset_card_of_nodup h.nodup,
      h.add_length])
    (fun x x' hx he => h.col_inj x x' (fun s hs hm => by
      obtain ⟨v, hv⟩ := (mem_pointCols_blockPoint w).1 hm
      exact hx s (List.mem_toFinset.2 hs) v hv) he)
    (fun _ hs _ hs' _ _ => h.col_exit_inj (List.mem_toFinset.1 hs) (List.mem_toFinset.1 hs'))
    (List.mem_toFinset.2 ht) e e'

/-- A cell whose weight is no unit is marked. -/
theorem pos_of_not_isUnit {p : Fin N × Fin N} (hp : ¬ IsUnit (W p)) : 0 < d p :=
  Nat.pos_of_ne_zero fun e => hp (h.isUnit p e)

/-- **Every column has a marked cell in the row of its `O`.** -/
theorem pos_O (c : Fin (size w)) :
    0 < d (col c, row ((diagram w (oriented w)).O c)) := by
  set D := diagram w (oriented w) with hD
  have hcol : (MvPolynomial.X c : MvPolynomial (Fin (size w)) ℚ) ∣ ∏ y, W (col c, y) := by
    by_cases hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)
    · rw [h.col_prod c hc, Diagram.prod_markWeight_col]
      exact dvd_mul_right _ _
    · push Not at hc
      obtain ⟨t, ht, hm⟩ := hc
      obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 hm
      rw [h.col_prod_deleted t ht e]
      cases e
      · exact (dvd_mul_right _ _).mul_left _
      · exact (dvd_mul_left _ _).mul_left _
  obtain ⟨p, -, hp⟩ := (MvPolynomial.X_prime.dvd_finsetProd_iff _).1 hcol
  refine h.pos_of_not_isUnit fun hu => ?_
  obtain ⟨y, rfl⟩ := h.row_surjective p
  have hrow : (MvPolynomial.X c : MvPolynomial (Fin (size w)) ℚ) ∣ ∏ x, W (x, row y) :=
    hp.trans (dvd_prod_of_mem (fun x => W (x, row y)) (mem_univ (col c)))
  suffices e : row y = row (D.O c) from MvPolynomial.X_prime.not_isUnit
    (isUnit_of_dvd_unit (e ▸ hp) hu)
  by_cases hy : ∀ t ∈ ts, y ∉ pointRows (blockPoint w t)
  · rw [h.row_prod y hy, ← D.O.apply_symm_apply y, Diagram.prod_markWeight_row,
      Equiv.apply_symm_apply] at hrow
    rcases MvPolynomial.X_prime.dvd_mul.1 hrow with h1 | h1
    · rw [eq_of_X_dvd_X h1, Equiv.apply_symm_apply]
    · obtain ⟨h2, h3⟩ := eq_of_X_dvd_add h1
      exact absurd (h3.trans h2.symm) (by
        have := D.symm_O_X_ne (D.X.symm y)
        rwa [Equiv.apply_symm_apply] at this)
  · push Not at hy
    obtain ⟨t, ht, hm⟩ := hy
    obtain ⟨u, rfl⟩ := (mem_pointRows_blockPoint w).1 hm
    rw [h.row_prod_deleted t ht u] at hrow
    obtain ⟨u', rfl⟩ : ∃ u', c = colIdx w (.step t (side w t u')) := by
      rcases eq_or_eq_of_X_dvd hrow with e | e
      · exact ⟨false, e⟩
      · exact ⟨true, e⟩
    rw [show D.O (colIdx w (.step t (side w t u'))) = rowIdx w (.block t u') by
      rw [← symm_O_block w (oriented w) t u', Equiv.apply_symm_apply]]
    exact h.row_block_eq ht u u'

/-- **A column away from the deleted blocks has a marked cell in the row of its `X`.** -/
theorem pos_X {c : Fin (size w)} (hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) :
    0 < d (col c, row ((diagram w (oriented w)).X c)) := by
  refine h.pos_of_not_isUnit fun hu => ?_
  rw [h.weight_eq c _ hc (X_notMem hc), Diagram.markWeight_X] at hu
  simpa using hu.map (MvPolynomial.eval fun _ : Fin (size w) => (0 : ℚ))

/-- A left end is marked only at its `O` and in its top row. -/
theorem left_cells (k : Fin m) :
    d (col (colIdx w (.left k)), row (rowIdx w (.strand k 0))) = 1 ∧
      d (col (colIdx w (.left k)), row (rowIdx w (.top k))) = 1 ∧
      ∀ y, y ≠ row (rowIdx w (.strand k 0)) → y ≠ row (rowIdx w (.top k)) →
        d (col (colIdx w (.left k)), y) = 0 := by
  set D := diagram w (oriented w) with hD
  have hO : D.O (colIdx w (.left k)) = rowIdx w (.strand k 0) := diagram_O w _ _
  have hX : D.X (colIdx w (.left k)) = rowIdx w (.top k) := diagram_X w _ _
  have hc : ∀ t ∈ ts, colIdx w (.left k) ∉ pointCols (blockPoint w t) :=
    colIdx_notMem_of_ne ts fun _ _ => by simp
  have h1 : d (col (colIdx w (.left k)), row (rowIdx w (.strand k 0))) = 1 := by
    have e := h.weight_eq _ (D.O (colIdx w (.left k))) hc
      (hO ▸ rowIdx_notMem_of_ne ts fun _ _ => by simp)
    rw [Diagram.markWeight_O, hO] at e
    have := h.isHomogeneous (col (colIdx w (.left k)), row (rowIdx w (.strand k 0)))
    rw [e] at this
    exact this.inj_right (isHomogeneous_X _ _) (X_ne_zero _)
  have h2 : d (col (colIdx w (.left k)), row (rowIdx w (.top k))) = 1 := by
    have e := h.weight_eq _ _ hc (IsMergedVertex.X_notMem hc)
    rw [Diagram.markWeight_X, hX] at e
    have := h.isHomogeneous (col (colIdx w (.left k)), row (rowIdx w (.top k)))
    rw [e] at this
    refine this.inj_right ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) fun e0 => ?_
    simpa using congrArg (MvPolynomial.eval fun _ : Fin (size w) => (1 : ℚ)) e0
  refine ⟨h1, h2, fun y hy hy' => ?_⟩
  have hne : row (rowIdx w (.strand k 0)) ≠ row (rowIdx w (.top k)) := fun e => by
    have := h.row_inj _ _ (rowIdx_notMem_of_ne ts fun _ _ => by simp) e
    simp at this
  have hs := h.crossingless.col_sum (col (colIdx w (.left k)))
  have hle : ∑ z ∈ ({row (rowIdx w (.strand k 0)), row (rowIdx w (.top k)), y} : Finset (Fin N)),
      d (col (colIdx w (.left k)), z) ≤ ∑ z, d (col (colIdx w (.left k)), z) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [hne, hy.symm]), sum_pair hy'.symm, h1, h2, hs] at hle
  omega

/-- A top row is marked only at its two ends. -/
theorem top_cells (k : Fin m) :
    d (col (colIdx w (.right k)), row (rowIdx w (.top k))) = 1 ∧
      ∀ x, x ≠ col (colIdx w (.left k)) → x ≠ col (colIdx w (.right k)) →
        d (x, row (rowIdx w (.top k))) = 0 := by
  obtain ⟨-, h2, -⟩ := h.left_cells k
  set D := diagram w (oriented w) with hD
  have hO : D.O (colIdx w (.right k)) = rowIdx w (.top k) := diagram_O w _ _
  have h1 : d (col (colIdx w (.right k)), row (rowIdx w (.top k))) = 1 := by
    have e := h.weight_eq _ (D.O (colIdx w (.right k)))
      (colIdx_notMem_of_ne ts (c := Col.right k) fun _ _ => by simp)
      (hO ▸ rowIdx_notMem_of_ne ts fun _ _ => by simp)
    rw [Diagram.markWeight_O, hO] at e
    have := h.isHomogeneous (col (colIdx w (.right k)), row (rowIdx w (.top k)))
    rw [e] at this
    exact this.inj_right (isHomogeneous_X _ _) (X_ne_zero _)
  refine ⟨h1, fun x hx hx' => ?_⟩
  have hne : col (colIdx w (.left k)) ≠ col (colIdx w (.right k)) := fun e => by
    have := h.col_inj _ _ (colIdx_notMem_of_ne ts fun _ _ => by simp) e
    simp at this
  have hs := h.crossingless.row_sum (row (rowIdx w (.top k)))
  have hle : ∑ z ∈ ({col (colIdx w (.left k)), col (colIdx w (.right k)), x} : Finset (Fin N)),
      d (z, row (rowIdx w (.top k))) ≤ ∑ z, d (z, row (rowIdx w (.top k))) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [hne, hx.symm]), sum_pair hx'.symm, h1, h2, hs] at hle
  omega

end IsMergedVertex

variable (w) in
/-- A merged grid of the designed grid whose left ends below `n` are the first columns and whose
top rows below `n` are the last rows. -/
structure IsCutVertex (n : ℕ) (ts : List (Fin w.length)) {N : ℕ}
    (W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ) (d : Fin N × Fin N → ℕ)
    (col row : Fin (size w) → Fin N) : Prop extends IsMergedVertex w ts W d col row where
  /-- There is a cut strand. -/
  pos : 0 < n
  /-- The cut strands are strands. -/
  le : n ≤ m
  /-- The left ends below `n` are the first columns. -/
  left_val : ∀ i : Fin m, (i : ℕ) < n → (col (colIdx w (.left i)) : ℕ) = i
  /-- The top rows below `n` are the last rows. -/
  top_val : ∀ i : Fin m, (i : ℕ) < n → (row (rowIdx w (.top i)) : ℕ) + i + 1 = N

/-- The column of the gathered grid of a column of the designed grid. -/
abbrev gatherCol (n Q : ℕ) (col : Fin (size w) → Fin N) (x : Fin (size w)) : Fin (Q + 1) :=
  colFold (Nat.succ_pos Q) (n - 1) (col x)

/-- The row of the gathered grid of a row of the designed grid. -/
abbrev gatherRow (Q : ℕ) (row : Fin (size w) → Fin N) (y : Fin (size w)) : Fin (Q + 1) :=
  rowFold (Nat.succ_pos Q) (row y)

/-- The degrees of the gathered grid. -/
def cutDegree (n Q : ℕ) (d : Fin N × Fin N → ℕ) (p : Fin (Q + 1) × Fin (Q + 1)) : ℕ :=
  ∑ z ∈ univ.filter (fun z : Fin N × Fin N => colFold (Nat.succ_pos Q) (n - 1) z.1 = p.1 ∧
    rowFold (Nat.succ_pos Q) z.2 = p.2), d z

namespace IsCutVertex

variable {n Q : ℕ} (h : IsCutVertex w n ts W d col row) (hN : Q + 1 + (n - 1) = N)

include h

/-- The cut left ends are the first columns. -/
theorem col_lt_iff {x : Fin (size w)} :
    (col x : ℕ) < n ↔ ∃ k : Fin m, (k : ℕ) < n ∧ x = colIdx w (.left k) := by
  refine ⟨fun hx => ⟨⟨col x, hx.trans_le h.le⟩, hx, ?_⟩, ?_⟩
  · exact h.col_inj _ x (colIdx_notMem_of_ne ts fun _ _ => by simp)
      (Fin.ext (h.left_val ⟨col x, hx.trans_le h.le⟩ hx).symm)
  · rintro ⟨k, hk, rfl⟩
    rwa [h.left_val k hk]

/-- The cut top rows are the last rows. -/
theorem le_row_iff {y : Fin (size w)} :
    N ≤ (row y : ℕ) + n ↔ ∃ k : Fin m, (k : ℕ) < n ∧ y = rowIdx w (.top k) := by
  have := (row y).isLt
  have := h.pos
  have := h.le
  refine ⟨fun hy => ?_, ?_⟩
  · have hk : N - 1 - (row y : ℕ) < n := by omega
    refine ⟨⟨_, hk.trans_le h.le⟩, hk, h.row_inj _ y (rowIdx_notMem_of_ne ts fun _ _ => by simp)
      (Fin.ext ?_)⟩
    have := h.top_val ⟨_, hk.trans_le h.le⟩ hk
    simp only at this
    omega
  · rintro ⟨k, hk, rfl⟩
    have := h.top_val k hk
    omega

include hN

/-- The first gathered column holds exactly the cut left ends. -/
theorem gatherCol_eq_zero_iff {x : Fin (size w)} :
    gatherCol n Q col x = 0 ↔ ∃ k : Fin m, (k : ℕ) < n ∧ x = colIdx w (.left k) := by
  rw [← h.col_lt_iff, Fin.ext_iff, val_colFold, Fin.val_zero]
  have := (col x).isLt
  have := h.pos
  omega

/-- The last gathered row holds exactly the cut top rows. -/
theorem gatherRow_eq_last_iff {y : Fin (size w)} :
    gatherRow Q row y = Fin.last Q ↔ ∃ k : Fin m, (k : ℕ) < n ∧ y = rowIdx w (.top k) := by
  rw [← h.le_row_iff, Fin.ext_iff, val_rowFold, Fin.val_last]
  have := (row y).isLt
  have := h.pos
  omega

omit h in
/-- A column outside the first lies alone over its image. -/
theorem colFold_inj {z z' : Fin N} (hz : colFold (Nat.succ_pos Q) (n - 1) z ≠ 0)
    (e : colFold (Nat.succ_pos Q) (n - 1) z' = colFold (Nat.succ_pos Q) (n - 1) z) : z' = z := by
  rw [ne_eq, Fin.ext_iff, val_colFold, Fin.val_zero] at hz
  rw [Fin.ext_iff, val_colFold, val_colFold] at e
  have := z.isLt
  have := z'.isLt
  exact Fin.ext (by omega)

omit h in
/-- A row outside the last lies alone over its image. -/
theorem rowFold_inj {z z' : Fin N} (hz : rowFold (Nat.succ_pos Q) z ≠ Fin.last Q)
    (e : rowFold (Nat.succ_pos Q) z' = rowFold (Nat.succ_pos Q) z) : z' = z := by
  rw [ne_eq, Fin.ext_iff, val_rowFold, Fin.val_last] at hz
  rw [Fin.ext_iff, val_rowFold, val_rowFold] at e
  have := z.isLt
  have := z'.isLt
  exact Fin.ext (by omega)

omit h hN in
/-- A marked cell gives a marked cell of the gathered grid. -/
theorem cutDegree_pos {z : Fin N × Fin N} (hz : 0 < d z) :
    0 < cutDegree n Q d (colFold (Nat.succ_pos Q) (n - 1) z.1, rowFold (Nat.succ_pos Q) z.2) :=
  hz.trans_le (single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
    (mem_filter.2 ⟨mem_univ _, rfl, rfl⟩))

omit h hN in
/-- A marked cell of the gathered grid comes from a marked cell. -/
theorem exists_of_cutDegree_pos {p : Fin (Q + 1) × Fin (Q + 1)} (hp : 0 < cutDegree n Q d p) :
    ∃ x y : Fin N, 0 < d (x, y) ∧ colFold (Nat.succ_pos Q) (n - 1) x = p.1 ∧
      rowFold (Nat.succ_pos Q) y = p.2 := by
  obtain ⟨⟨x, y⟩, hz, hne⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  exact ⟨x, y, Nat.pos_of_ne_zero hne, (mem_filter.1 hz).2⟩

/-- **The gathered degrees are winged.** -/
theorem isWinged : IsWinged (cutDegree n Q d) := by
  have hpos := h.pos
  refine ⟨fun j hj => ?_, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y : Fin N, rowFold (Nat.succ_pos Q) y = j :=
      ⟨⟨j, by omega⟩, Fin.ext (by simp only [val_rowFold]; omega)⟩
    rw [← h.crossingless.row_sum y]
    rw [← sum_fiberwise univ (colFold (Nat.succ_pos Q) (n - 1)) fun x => d (x, y)]
    refine sum_congr rfl fun a _ => ?_
    refine sum_nbij' (fun z => z.1) (fun x => (x, y)) ?_ ?_ ?_ ?_ ?_
    · exact fun z hz => by simpa using (mem_filter.1 hz).2.1
    · exact fun x hx => by simpa using hx
    · exact fun z hz => Prod.ext rfl (rowFold_inj hN hj (mem_filter.1 hz).2.2).symm
    · exact fun x _ => rfl
    · exact fun z hz => congrArg d (Prod.ext rfl (rowFold_inj hN hj (mem_filter.1 hz).2.2))
  · obtain ⟨z, rfl⟩ : ∃ z : Fin N, colFold (Nat.succ_pos Q) (n - 1) z = x :=
      ⟨⟨x + (n - 1), by omega⟩, Fin.ext (by simp only [val_colFold]; omega)⟩
    rw [← h.crossingless.col_sum z]
    rw [← sum_fiberwise univ (rowFold (Nat.succ_pos Q)) fun y => d (z, y)]
    refine sum_congr rfl fun a _ => ?_
    refine sum_nbij' (fun p => p.2) (fun y => (z, y)) ?_ ?_ ?_ ?_ ?_
    · exact fun p hp => by simpa using (mem_filter.1 hp).2.2
    · exact fun y hy => by simpa using hy
    · exact fun p hp => Prod.ext (colFold_inj hN hx (mem_filter.1 hp).2.1).symm rfl
    · exact fun y _ => rfl
    · exact fun p hp => congrArg d (Prod.ext (colFold_inj hN hx (mem_filter.1 hp).2.1) rfl)
  · have hp : (0 : ℕ) < n := h.pos
    let k : Fin m := ⟨0, hp.trans_le h.le⟩
    have := cutDegree_pos (n := n) (Q := Q) (d := d)
      (z := (col (colIdx w (.left k)), row (rowIdx w (.top k))))
      (by rw [(h.left_cells k).2.1]; exact one_pos)
    rwa [show colFold (Nat.succ_pos Q) (n - 1) (col (colIdx w (.left k))) = 0 from
        (h.gatherCol_eq_zero_iff hN).2 ⟨k, hp, rfl⟩,
      show rowFold (Nat.succ_pos Q) (row (rowIdx w (.top k))) = Fin.last Q from
        (h.gatherRow_eq_last_iff hN).2 ⟨k, hp, rfl⟩] at this
  · intro a b c s j t ha hb hs ht hac hcb hsj hjt
    obtain ⟨a₁, j₁, ha₁, rfl, rfl⟩ := exists_of_cutDegree_pos ha
    obtain ⟨b₁, j₂, hb₁, rfl, hj₂⟩ := exists_of_cutDegree_pos hb
    obtain ⟨c₁, s₁, hs₁, rfl, rfl⟩ := exists_of_cutDegree_pos hs
    obtain ⟨c₂, t₁, ht₁, hc₂, rfl⟩ := exists_of_cutDegree_pos ht
    obtain rfl := rowFold_inj hN (ne_of_lt (hjt.trans_le (Fin.le_last _))) hj₂
    obtain rfl := colFold_inj hN ((Fin.zero_le _).trans_lt hac).ne' hc₂
    simp only [Fin.lt_def, val_colFold, val_rowFold] at hac hcb hsj hjt
    exact h.crossingless.noCrossing a₁ b₁ c₂ s₁ j₂ t₁ ha₁ hb₁ hs₁ ht₁
      (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega))
      (Fin.lt_def.2 (by omega))

end IsCutVertex

end Grid.BraidGrid
