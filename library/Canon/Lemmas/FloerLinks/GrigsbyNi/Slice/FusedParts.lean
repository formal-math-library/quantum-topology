/-
The parts of a gathered merged grid follow the segments of the smoothing.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedLines
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.ThroughIff
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedComponents

/-!
# Parts of a gathered merged grid

A part of the gathered grid that holds the marked cell of a column in the row of its `O` holds
those of the columns following it and preceding it, unless a cut end lies between them.  So a part
holds the two ends of a cut strand that runs through, and a state that is through gives separated
parts, while one that is not gives a part with two ends in one wing.

## Main results

* `Grid.BraidGrid.IsCutVertex.mem_iff_of_eqvGen`,
  `Grid.BraidGrid.IsCutVertex.mem_iff_of_smoothingJoin`.
* `Grid.BraidGrid.IsCutVertex.isSeparated`, `Grid.BraidGrid.IsCutVertex.exists_two_ends`.
-/

open Finset Function Dowlin Relation

namespace Grid.BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {ts : List (Fin w.length)} {N Q : ℕ}
  {W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ} {d : Fin N × Fin N → ℕ}
  {col row : Fin (size w) → Fin N}

variable (w) in
/-- The cell of the gathered grid of the `O` of a column. -/
abbrev outCell (n Q : ℕ) (col row : Fin (size w) → Fin N) (c : Fin (size w)) :
    Fin (Q + 1) × Fin (Q + 1) :=
  (gatherCol n Q col c, gatherRow Q row ((diagram w (oriented w)).O c))

variable (w) in
/-- The `X` of the column of a position and a height is the strand row there. -/
theorem diagram_X_columnAt (r : Fin w.length → Bool) (k : Fin m) (s : Fin (w.length + 1)) :
    (diagram w r).X (columnAt w k s) = rowIdx w (.strand k s) := by
  unfold columnAt
  split_ifs with hs
  · rw [diagram_X]
    rfl
  · obtain rfl : s = Fin.last w.length :=
      Fin.ext (by have := s.isLt; simp only [Fin.val_last]; omega)
    rw [diagram_X]
    rfl

variable (w) in
/-- The column of a position and a height is no left end and at no block. -/
theorem columnAt_ne (k : Fin m) (s : ℕ) :
    (∀ k', columnAt w k s ≠ colIdx w (.left k')) ∧
      ∀ t e, columnAt w k s ≠ colIdx w (.exit t e) := by
  unfold columnAt
  split_ifs <;> simp

namespace IsCutVertex

variable (h : IsCutVertex w n ts W d col row) (hN : Q + 1 + (n - 1) = N)
  {T : Set (Fin (Q + 1) × Fin (Q + 1))} (hT : IsWingPart (cutDegree n Q d) T)

include h hN hT

omit hN in
/-- A part holds the cells of two columns in one column outside the first, or none. -/
theorem mem_iff_of_col {a c : Fin (size w)} (e : gatherCol n Q col a = gatherCol n Q col c)
    (hc : gatherCol n Q col c ≠ 0) :
    outCell w n Q col row a ∈ T ↔ outCell w n Q col row c ∈ T := by
  have key : ∀ a c : Fin (size w), gatherCol n Q col a = gatherCol n Q col c →
      gatherCol n Q col c ≠ 0 → outCell w n Q col row a ∈ T → outCell w n Q col row c ∈ T := by
    intro a c e hc ha
    have h' := hT.mem_col _ ha (show gatherCol n Q col a ≠ 0 by rw [e]; exact hc)
      (gatherRow Q row ((diagram w (oriented w)).O c))
    rw [show (outCell w n Q col row a).1 = gatherCol n Q col c from e] at h'
    exact h' (cutDegree_pos (h.pos_O c))
  exact ⟨key a c e hc, key c a e.symm (by rw [e]; exact hc)⟩

omit hN in
/-- A part holds the cells of two columns in one row outside the last, or none. -/
theorem mem_iff_of_row {a c : Fin (size w)}
    (e : gatherRow Q row ((diagram w (oriented w)).O a) =
      gatherRow Q row ((diagram w (oriented w)).O c))
    (hc : gatherRow Q row ((diagram w (oriented w)).O c) ≠ Fin.last Q) :
    outCell w n Q col row a ∈ T ↔ outCell w n Q col row c ∈ T := by
  have key : ∀ a c : Fin (size w), gatherRow Q row ((diagram w (oriented w)).O a) =
      gatherRow Q row ((diagram w (oriented w)).O c) →
      gatherRow Q row ((diagram w (oriented w)).O c) ≠ Fin.last Q →
      outCell w n Q col row a ∈ T → outCell w n Q col row c ∈ T := by
    intro a c e hc ha
    have h' := hT.mem_row _ ha
      (show gatherRow Q row ((diagram w (oriented w)).O a) ≠ Fin.last Q by rw [e]; exact hc)
      (gatherCol n Q col c)
    rw [show (outCell w n Q col row a).2 = gatherRow Q row ((diagram w (oriented w)).O c) from e]
      at h'
    exact h' (cutDegree_pos (h.pos_O c))
  exact ⟨key a c e hc, key c a e.symm (by rw [e]; exact hc)⟩

/-- **Columns following one another** away from the deleted blocks and the cut ends. -/
theorem mem_iff_link {a c : Fin (size w)} (hc : ∀ t ∈ ts, c ∉ pointCols (blockPoint w t))
    (hk : ∀ k : Fin m, (k : ℕ) < n → c ≠ colIdx w (.left k))
    (e : (diagram w (oriented w)).O a = (diagram w (oriented w)).X c) :
    outCell w n Q col row a ∈ T ↔ outCell w n Q col row c ∈ T := by
  have hc0 : gatherCol n Q col c ≠ 0 := fun e0 => by
    obtain ⟨k, hkn, rfl⟩ := (h.gatherCol_eq_zero_iff hN).1 e0
    exact hk k hkn rfl
  have hrow : gatherRow Q row ((diagram w (oriented w)).O a) ≠ Fin.last Q := fun e0 => by
    obtain ⟨k, hkn, hy⟩ := (h.gatherRow_eq_last_iff hN).1 e0
    refine hk k hkn ((diagram w (oriented w)).X.injective ?_)
    rw [← e, hy, diagram_X]
    rfl
  have e' : gatherRow Q row ((diagram w (oriented w)).X c) =
      gatherRow Q row ((diagram w (oriented w)).O a) := congrArg (gatherRow Q row) e.symm
  have hv : 0 < cutDegree n Q d (gatherCol n Q col c,
      gatherRow Q row ((diagram w (oriented w)).X c)) := cutDegree_pos (h.pos_X hc)
  rw [e'] at hv
  suffices H : ∀ A C r r' : Fin (Q + 1), C ≠ 0 → r ≠ Fin.last Q → 0 < cutDegree n Q d (A, r) →
      0 < cutDegree n Q d (C, r) → 0 < cutDegree n Q d (C, r') → ((A, r) ∈ T ↔ (C, r') ∈ T) from
    H (gatherCol n Q col a) (gatherCol n Q col c)
      (gatherRow Q row ((diagram w (oriented w)).O a))
      (gatherRow Q row ((diagram w (oriented w)).O c)) hc0 hrow
      (cutDegree_pos (z := (col a, row ((diagram w (oriented w)).O a))) (h.pos_O a)) hv
      (cutDegree_pos (z := (col c, row ((diagram w (oriented w)).O c))) (h.pos_O c))
  intro A C r r' hC hr hA hCr hCr'
  exact ⟨fun hm => hT.mem_col (C, r) (hT.mem_row (A, r) hm hr C hCr) hC r' hCr',
    fun hm => hT.mem_row (C, r) (hT.mem_col (C, r') hm hC r hCr) hr A hA⟩

/-- The cells of a column of a position and a height and of the one following it. -/
theorem mem_iff_columnAt (k : Fin m) (s : Fin (w.length + 1)) :
    outCell w n Q col row (colIdx w (colO w (.strand k s))) ∈ T ↔
      outCell w n Q col row (columnAt w k s) ∈ T := by
  obtain ⟨h1, h2⟩ := columnAt_ne w k (s : ℕ)
  refine h.mem_iff_link hN hT (fun t _ hm => ?_) (fun k' _ => h1 k') ?_
  · obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 hm
    exact h2 t e he
  · rw [diagram_X_columnAt, diagram_O, rowO_colO]

/-- The cells along a block that is not deleted. -/
theorem mem_iff_exit {t : Fin w.length} (ht : t ∉ ts) (e : Bool) :
    outCell w n Q col row (colIdx w (.step t (side w t (!(sgn w t ^^ e))))) ∈ T ↔
      outCell w n Q col row (colIdx w (.exit t e)) ∈ T := by
  refine h.mem_iff_link hN hT (colIdx_exit_notMem_of_notMem ht e) (fun k _ => by simp) ?_
  rw [diagram_X, show rowX w (oriented w) (.exit t e) = .block t (!(sgn w t ^^ e)) by
    simp [rowX, oriented], ← symm_O_block w (oriented w) t, Equiv.apply_symm_apply]

/-- The cells at the two steps into a deleted block. -/
theorem mem_iff_steps {t : Fin w.length} (ht : t ∈ ts) (u u' : Bool) :
    outCell w n Q col row (colIdx w (.step t (side w t u))) ∈ T ↔
      outCell w n Q col row (colIdx w (.step t (side w t u'))) ∈ T := by
  have hO : ∀ v, (diagram w (oriented w)).O (colIdx w (.step t (side w t v))) =
      rowIdx w (.block t v) := fun v => by
    rw [← symm_O_block w (oriented w) t v, Equiv.apply_symm_apply]
  refine h.mem_iff_of_row hT ?_ fun e => ?_
  · rw [hO, hO, gatherRow, h.row_block_eq ht u u']
  · obtain ⟨k, -, hy⟩ := (h.gatherRow_eq_last_iff hN).1 e
    simp [hO] at hy

/-- The cells at the two columns out of a deleted block. -/
theorem mem_iff_exits {t : Fin w.length} (ht : t ∈ ts) (e e' : Bool) :
    outCell w n Q col row (colIdx w (.exit t e)) ∈ T ↔
      outCell w n Q col row (colIdx w (.exit t e')) ∈ T := by
  refine h.mem_iff_of_col hT ?_ fun e0 => ?_
  · rw [gatherCol, h.col_exit_eq ht e e']
  · obtain ⟨k, -, hy⟩ := (h.gatherCol_eq_zero_iff hN).1 e0
    simp at hy

/-- The cell below a point of the smoothing. -/
theorem mem_iff_below {t : Fin w.length} (u : Bool) :
    outCell w n Q col row (colIdx w (.exit t (!(sgn w t ^^ u)))) ∈ T ↔
      outCell w n Q col row (columnAt w (side w t u) (t.succ : Fin (w.length + 1))) ∈ T := by
  rw [← h.mem_iff_columnAt hN hT (side w t u) t.succ]
  simp only [colO, Fin.succ_ne_zero, dite_false, Fin.pred_succ, side]
  have hne := lo_ne_hi w t
  cases u <;> cases sgn w t <;> simp [hne.symm]

/-- **A part follows the segments of the partial closure.** -/
theorem mem_iff_of_stateJoin {R : Fin w.length → Bool} (hR : ∀ t, t ∈ ts ↔ R t = true)
    {x y : Fin (w.length + 1) × Fin m} (hxy : StateJoin w n R x y) :
    outCell w n Q col row (columnAt w x.2 x.1) ∈ T ↔
      outCell w n Q col row (columnAt w y.2 y.1) ∈ T := by
  have hcast : ∀ (t : Fin w.length) (k : Fin m),
      columnAt w k (t.castSucc : Fin (w.length + 1)) = colIdx w (.step t k) := fun t k => by
    simp [columnAt]
  cases hxy with
  | vertical t k hk =>
    rw [hcast]
    by_cases hmem : k ∈ ({lo w t, hi w t} : Finset _)
    · have ht : t ∉ ts := fun ht => by simp [(hR t).1 ht] at hk; simp [hk] at hmem
      obtain ⟨u, rfl⟩ : ∃ u, k = side w t u := by
        rcases mem_insert.1 hmem with rfl | h'
        · exact ⟨false, rfl⟩
        · exact ⟨true, mem_singleton.1 h'⟩
      rw [← h.mem_iff_below hN hT, ← h.mem_iff_exit hN hT ht]
      cases sgn w t <;> cases u <;> simp
    · rw [← h.mem_iff_columnAt hN hT k t.succ]
      simp only [mem_insert, mem_singleton, not_or] at hmem
      simp [colO, hmem.1, hmem.2]
  | lower t ht =>
    rw [hcast, hcast]
    exact h.mem_iff_steps hN hT ((hR t).2 ht) false true
  | upper t ht =>
    show outCell w n Q col row (columnAt w (side w t false) _) ∈ T ↔
      outCell w n Q col row (columnAt w (side w t true) _) ∈ T
    rw [← h.mem_iff_below hN hT, ← h.mem_iff_below hN hT]
    exact h.mem_iff_exits hN hT ((hR t).2 ht) _ _
  | closing k hk =>
    rw [← h.mem_iff_columnAt hN hT k 0,
      show colO w (.strand k 0) = .left k by simp [colO],
      ← h.mem_iff_link hN hT (a := colIdx w (.right k))
        (colIdx_notMem_of_ne ts fun _ _ => by simp) (fun k' hk' e => by
          have := Col.left.inj ((colIdx w).injective e)
          omega) (by rw [diagram_O, diagram_X]; rfl)]
    simp [columnAt]

/-- A part follows the components of the partial closure. -/
theorem mem_iff_of_eqvGen {R : Fin w.length → Bool} (hR : ∀ t, t ∈ ts ↔ R t = true)
    {x y : Fin (w.length + 1) × Fin m} (hxy : EqvGen (StateJoin w n R) x y) :
    outCell w n Q col row (columnAt w x.2 x.1) ∈ T ↔
      outCell w n Q col row (columnAt w y.2 y.1) ∈ T := by
  induction hxy with
  | rel x y hxy => exact h.mem_iff_of_stateJoin hN hT hR hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The two cut ends of a position in a part. -/
theorem mem_iff_cut (k : Fin m) :
    (outCell w n Q col row (colIdx w (.left k)) ∈ T ↔
      outCell w n Q col row (columnAt w k (0 : Fin (w.length + 1))) ∈ T) ∧
    (outCell w n Q col row (colIdx w (.right k)) ∈ T ↔
      outCell w n Q col row (columnAt w k (Fin.last w.length : Fin (w.length + 1))) ∈ T) := by
  constructor
  · rw [← h.mem_iff_columnAt hN hT k 0]
    simp [colO]
  · simp [columnAt]

/-- **A part without ends follows the segments of the full smoothing.** -/
theorem mem_iff_of_smoothingJoin (hin : ∀ v ∈ T, v.1 ≠ 0 ∧ v.2 ≠ Fin.last Q)
    {r : Fin w.length → Bool} (hr : ∀ t, t ∈ ts ↔ r t = false) {a c : Fin (size w)}
    (hac : (diagram w (crossings w)).SmoothingJoin (colW w) (colE w) r a c) :
    outCell w n Q col row a ∈ T ↔ outCell w n Q col row c ∈ T := by
  cases hac with
  | outside hc e =>
    obtain ⟨c, rfl⟩ := (colIdx w).surjective c
    have hmem : ∀ t, colIdx w c ∉ pointCols (blockPoint w t) := fun t ht => by
      obtain ⟨b, hb⟩ := (mem_pointCols_blockPoint w).1 ht
      cases b
      · exact (hc t).1 hb
      · exact (hc t).2 hb
    have e' : (diagram w (oriented w)).O a = (diagram w (oriented w)).X (colIdx w c) := by
      refine e.trans ?_
      exact diagram_X_eq_of_notMem w (crossings w) (oriented w) (c := c)
        (i := (diagram w (crossings w)).X (colIdx w c))
        (fun t ht => absurd ht (hmem t)) rfl
    by_cases hk : ∃ k : Fin m, (k : ℕ) < n ∧ colIdx w c = colIdx w (.left k)
    · obtain ⟨k, hk, hck⟩ := hk
      rw [hck] at e' ⊢
      rw [diagram_X] at e'
      obtain rfl : a = colIdx w (.right k) := (diagram w (oriented w)).O.injective
        (e'.trans (diagram_O w (oriented w) (.right k)).symm)
      exact iff_of_false (fun ha => (hin _ ha).2 ((h.gatherRow_eq_last_iff hN).2
          ⟨k, hk, by rw [diagram_O]; rfl⟩))
        fun hl => (hin _ hl).1 ((h.gatherCol_eq_zero_iff hN).2 ⟨k, hk, rfl⟩)
    · push Not at hk
      exact h.mem_iff_link hN hT (fun t _ => hmem t) hk e'
  | @orientedW t _ hr' e =>
    obtain rfl := eq_colO_rowX w e
    rw [colE, OrderIso.symm_apply_apply, colO_rowX_exit, colW,
      ← h.mem_iff_exit hN hT (fun ht => by simp [(hr t).1 ht] at hr') false]
    cases sgn w t <;> simp
  | @orientedE t _ hr' e =>
    obtain rfl := eq_colO_rowX w e
    rw [colW, OrderIso.symm_apply_apply, colO_rowX_exit, colE,
      ← h.mem_iff_exit hN hT (fun ht => by simp [(hr t).1 ht] at hr') true]
    cases sgn w t <;> simp
  | @incoming t _ _ hr' ha hb =>
    obtain rfl := eq_colO_rowX w ha
    obtain rfl := eq_colO_rowX w hb
    simp only [colW, colE, OrderIso.symm_apply_apply, colO_rowX_exit]
    exact h.mem_iff_steps hN hT ((hr t).2 hr') _ _
  | @outgoing t hr' => exact h.mem_iff_exits hN hT ((hr t).2 hr') false true

end IsCutVertex

namespace IsCutVertex

variable (h : IsCutVertex w n ts W d col row) (hN : Q + 1 + (n - 1) = N)

include h hN

/-- The cut end at the bottom of a position. -/
theorem left_end {k : Fin m} (hk : (k : ℕ) < n) :
    0 < cutDegree n Q d (outCell w n Q col row (colIdx w (.left k))) ∧
      (outCell w n Q col row (colIdx w (.left k))).1 = 0 ∧
      (outCell w n Q col row (colIdx w (.left k))).2 ≠ Fin.last Q := by
  refine ⟨cutDegree_pos (h.pos_O _), (h.gatherCol_eq_zero_iff hN).2 ⟨k, hk, rfl⟩, fun e => ?_⟩
  obtain ⟨k', -, hy⟩ := (h.gatherRow_eq_last_iff hN).1 e
  rw [diagram_O] at hy
  simp [rowO] at hy

/-- The cut end at the top of a position. -/
theorem right_end {k : Fin m} (hk : (k : ℕ) < n) :
    0 < cutDegree n Q d (outCell w n Q col row (colIdx w (.right k))) ∧
      (outCell w n Q col row (colIdx w (.right k))).1 ≠ 0 ∧
      (outCell w n Q col row (colIdx w (.right k))).2 = Fin.last Q := by
  refine ⟨cutDegree_pos (h.pos_O _), fun e => ?_,
    (h.gatherRow_eq_last_iff hN).2 ⟨k, hk, by rw [diagram_O]; rfl⟩⟩
  obtain ⟨k', -, hy⟩ := (h.gatherCol_eq_zero_iff hN).1 e
  simp at hy

/-- A marked cell of the first column but the corner is a cut end at the bottom. -/
theorem eq_left_end {v : Fin (Q + 1) × Fin (Q + 1)} (hv : 0 < cutDegree n Q d v)
    (h0 : v.1 = 0) (hl : v.2 ≠ Fin.last Q) :
    ∃ k : Fin m, (k : ℕ) < n ∧ v = outCell w n Q col row (colIdx w (.left k)) := by
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_of_cutDegree_pos hv
  obtain ⟨x, rfl⟩ := h.col_surjective x
  obtain ⟨k, hk, rfl⟩ := (h.gatherCol_eq_zero_iff hN).1 (hx.trans h0)
  refine ⟨k, hk, Prod.ext hx.symm ?_⟩
  obtain ⟨-, -, hz⟩ := h.left_cells k
  show v.2 = gatherRow Q row ((diagram w (oriented w)).O (colIdx w (.left k)))
  rw [← hy, diagram_O]
  by_cases h1 : y = row (rowIdx w (.strand k 0))
  · rw [h1]
    rfl
  by_cases h2 : y = row (rowIdx w (.top k))
  · exact absurd (hy.symm.trans (h2 ▸ (h.gatherRow_eq_last_iff hN).2 ⟨k, hk, rfl⟩)) hl
  · exact absurd (hz y h1 h2) hxy.ne'

/-- A marked cell of the last row but the corner is a cut end at the top. -/
theorem eq_right_end {v : Fin (Q + 1) × Fin (Q + 1)} (hv : 0 < cutDegree n Q d v)
    (h0 : v.1 ≠ 0) (hl : v.2 = Fin.last Q) :
    ∃ k : Fin m, (k : ℕ) < n ∧ v = outCell w n Q col row (colIdx w (.right k)) := by
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_of_cutDegree_pos hv
  obtain ⟨y, rfl⟩ := h.row_surjective y
  obtain ⟨k, hk, rfl⟩ := (h.gatherRow_eq_last_iff hN).1 (hy.trans hl)
  refine ⟨k, hk, Prod.ext ?_ (by
    show v.2 = gatherRow Q row ((diagram w (oriented w)).O (colIdx w (.right k)))
    rw [diagram_O]
    exact hy.symm)⟩
  obtain ⟨-, hz⟩ := h.top_cells k
  rw [← hx]
  by_cases h1 : x = col (colIdx w (.right k))
  · rw [h1]
  by_cases h2 : x = col (colIdx w (.left k))
  · exact absurd (hx.symm.trans (h2 ▸ (h.gatherCol_eq_zero_iff hN).2 ⟨k, hk, rfl⟩)) h0
  · exact absurd (hz x h2 h1) hxy.ne'

/-- The cut ends at the bottom of different positions lie in different rows, those at the top in
different columns. -/
theorem end_inj {k k' : Fin m} (hk' : (k' : ℕ) < n) :
    ((outCell w n Q col row (colIdx w (.left k))).2 =
      (outCell w n Q col row (colIdx w (.left k'))).2 → k = k') ∧
    ((outCell w n Q col row (colIdx w (.right k))).1 =
      (outCell w n Q col row (colIdx w (.right k'))).1 → k = k') := by
  constructor <;> intro e
  · have e' := rowFold_inj hN (h.left_end hN hk').2.2 e
    have := h.row_inj _ _
      (by rw [diagram_O]; exact rowIdx_notMem_of_ne ts fun _ _ => by simp [rowO])
      e'
    rw [diagram_O, diagram_O] at this
    simpa [rowO] using this
  · have e' := colFold_inj hN (h.right_end hN hk').2.1 e
    simpa using h.col_inj _ _ (colIdx_notMem_of_ne ts fun _ _ => by simp) e'

variable {R : Fin w.length → Bool} (hR : ∀ t, t ∈ ts ↔ R t = true)

include hR

/-- **A through state gives separated parts.** -/
theorem isSeparated (hthrough : IsThrough w n R) : IsSeparated (cutDegree n Q d) := by
  intro v hv hne hwing
  obtain ⟨k, hk, hvk⟩ : ∃ k : Fin m, (k : ℕ) < n ∧
      (v = outCell w n Q col row (colIdx w (.left k)) ∨
        v = outCell w n Q col row (colIdx w (.right k))) := by
    by_cases h0 : v.1 = 0
    · obtain ⟨k, hk, e⟩ := h.eq_left_end hN hv h0 fun e => hne (Prod.ext h0 e)
      exact ⟨k, hk, Or.inl e⟩
    · obtain ⟨k, hk, e⟩ := h.eq_right_end hN hv h0 (hwing.resolve_left h0)
      exact ⟨k, hk, Or.inr e⟩
  obtain ⟨S, hS, hvS, hends⟩ := (h.isWinged hN).exists_part_ends_le_two hv hne
  obtain ⟨hl, hr⟩ := h.mem_iff_cut hN hS k
  have hlr := hl.trans ((h.mem_iff_of_eqvGen hN hS hR (hthrough.eqvGen_top hk)).trans hr.symm)
  obtain ⟨hL, hR'⟩ : outCell w n Q col row (colIdx w (.left k)) ∈ S ∧
      outCell w n Q col row (colIdx w (.right k)) ∈ S := by
    rcases hvk with rfl | rfl
    exacts [⟨hvS, hlr.1 hvS⟩, ⟨hlr.2 hvS, hvS⟩]
  obtain ⟨hp, h0, -⟩ := h.left_end hN hk
  obtain ⟨hp', -, hlast⟩ := h.right_end hN hk
  have h1 : 1 ≤ colEnds (cutDegree n Q d) S := by
    refine hp.trans_le ?_
    rw [← Set.indicator_of_mem hL (cutDegree n Q d),
      ← Prod.mk.eta (p := outCell w n Q col row (colIdx w (.left k))), h0]
    exact single_le_sum (f := fun y => S.indicator (cutDegree n Q d) (0, y))
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  have h2 : 1 ≤ rowEnds (cutDegree n Q d) S := by
    refine hp'.trans_le ?_
    rw [← Set.indicator_of_mem hR' (cutDegree n Q d),
      ← Prod.mk.eta (p := outCell w n Q col row (colIdx w (.right k))), hlast]
    exact single_le_sum (f := fun x => S.indicator (cutDegree n Q d) (x, Fin.last Q))
      (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact ⟨S, hS, hvS, by omega, by omega⟩

/-- **A state that is not through gives a part with two ends in one wing.** -/
theorem exists_two_ends (hthrough : ¬ IsThrough w n R) :
    ∃ T, IsWingPart (cutDegree n Q d) T ∧
      (2 ≤ colEnds (cutDegree n Q d) T ∧ rowEnds (cutDegree n Q d) T = 0 ∨
        colEnds (cutDegree n Q d) T = 0 ∧ 2 ≤ rowEnds (cutDegree n Q d) T) := by
  classical
  rw [isThrough_iff, not_and_or] at hthrough
  rcases hthrough with hb | hb <;> push Not at hb <;> obtain ⟨k, k', hk, hk', e, hne⟩ := hb
  · obtain ⟨hp, h0, hl⟩ := h.left_end hN hk
    obtain ⟨hp', h0', -⟩ := h.left_end hN hk'
    obtain ⟨T, hT, hkT, hends⟩ :=
      (h.isWinged hN).exists_part_ends_le_two hp fun e' => hl (congrArg Prod.snd e')
    have hkT' := (h.mem_iff_cut hN hT k').1.2
      ((h.mem_iff_of_eqvGen hN hT hR e).1 ((h.mem_iff_cut hN hT k).1.1 hkT))
    refine ⟨T, hT, Or.inl ?_⟩
    have h2 : 2 ≤ colEnds (cutDegree n Q d) T := by
      refine le_trans ?_ (sum_le_sum_of_subset
        (f := fun y => T.indicator (cutDegree n Q d) (0, y)) (subset_univ
          ({(outCell w n Q col row (colIdx w (.left k))).2,
            (outCell w n Q col row (colIdx w (.left k'))).2} : Finset _)))
      rw [sum_pair fun e' => hne ((h.end_inj hN hk').1 e')]
      rw [show ((0 : Fin (Q + 1)), _) = outCell w n Q col row (colIdx w (.left k)) from
          Prod.ext h0.symm rfl, Set.indicator_of_mem hkT,
        show ((0 : Fin (Q + 1)), _) = outCell w n Q col row (colIdx w (.left k')) from
          Prod.ext h0'.symm rfl, Set.indicator_of_mem hkT']
      omega
    omega
  · obtain ⟨hp, h0, hl⟩ := h.right_end hN hk
    obtain ⟨hp', -, hl'⟩ := h.right_end hN hk'
    obtain ⟨T, hT, hkT, hends⟩ :=
      (h.isWinged hN).exists_part_ends_le_two hp fun e' => h0 (congrArg Prod.fst e')
    have hkT' := (h.mem_iff_cut hN hT k').2.2
      ((h.mem_iff_of_eqvGen hN hT hR e).1 ((h.mem_iff_cut hN hT k).2.1 hkT))
    refine ⟨T, hT, Or.inr ?_⟩
    have h2 : 2 ≤ rowEnds (cutDegree n Q d) T := by
      refine le_trans ?_ (sum_le_sum_of_subset
        (f := fun x => T.indicator (cutDegree n Q d) (x, Fin.last Q)) (subset_univ
          ({(outCell w n Q col row (colIdx w (.right k))).1,
            (outCell w n Q col row (colIdx w (.right k'))).1} : Finset _)))
      rw [sum_pair fun e' => hne ((h.end_inj hN hk').2 e')]
      rw [show (_, Fin.last Q) = outCell w n Q col row (colIdx w (.right k)) from
          Prod.ext rfl hl.symm, Set.indicator_of_mem hkT,
        show (_, Fin.last Q) = outCell w n Q col row (colIdx w (.right k')) from
          Prod.ext rfl hl'.symm, Set.indicator_of_mem hkT']
      omega
    omega

end IsCutVertex

end Grid.BraidGrid
