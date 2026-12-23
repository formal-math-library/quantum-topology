import Canon.Grid.Moves
import Canon.Lemmas.Grid.RowOrder

/-!
# The transpose of a grid diagram and the splitting of a column

Reflecting a grid diagram in its diagonal exchanges rows and columns.  A stabilization splits a
row and inserts a column next to a decoration of that row; read in the transposed direction, it
splits the column of that decoration and inserts a new row next to it.  If the new row is
inserted at any other level, the result is still obtained from the diagram by grid moves: by a
stabilization followed by commutations of the new row with its neighbours.  These moves respect
labels of the columns, if the two columns that replace the split column carry its label.

## Main definitions and results

* `Grid.Diagram.transpose`: the transpose of a grid diagram.
* `Grid.Diagram.IsColSplit`: a diagram arises from another by splitting a column and inserting a
  new row at any level.
* `Grid.Diagram.IsColSplit.lMoveEquiv`: such a split is a sequence of labelled grid moves.
-/

namespace Grid

namespace Diagram

open Equiv

variable {n : ℕ}

/-- The transpose of a grid diagram: the decoration in column `i` and row `j` goes to column `j`
and row `i`. -/
def transpose (G : Diagram n) : Diagram n where
  O := G.O⁻¹
  X := G.X⁻¹
  O_ne_X i h := G.O_ne_X (G.O.symm i) (by
    have h' : G.O.symm i = G.X.symm i := h
    rw [apply_symm_apply, h', apply_symm_apply])

/-- The value of `Fin.succAbove`. -/
theorem val_succAbove' (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else i + 1 := by
  unfold Fin.succAbove
  by_cases h : i.castSucc < p
  · rw [if_pos h]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    rw [if_pos h, Fin.val_castSucc]
  · rw [if_neg h]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    rw [if_neg h, Fin.val_succ]

/-- The height of a decoration outside the split row after the splitting. -/
theorem val_splitRow_of_ne {j : Fin n} (t : Fin n.succ) {r : Fin n} (h : r ≠ j) :
    (splitRow j t r : ℕ) = if (r : ℕ) < j then (r : ℕ) else r + 1 := by
  unfold splitRow
  rw [if_neg h]
  by_cases h1 : r < j
  · rw [if_pos h1]
    rw [Fin.lt_def] at h1
    rw [if_pos h1, Fin.val_castSucc]
  · rw [if_neg h1]
    rw [Fin.lt_def] at h1
    rw [if_neg h1, Fin.val_succ]

/-- Outside the split row, splitting the row `j` moves the rows as the insertion of a new row at
either of the two places of the split row does. -/
theorem splitRow_eq_succAbove {j : Fin n} {t : Fin n.succ}
    (ht : (t : ℕ) = j ∨ (t : ℕ) = j + 1) (t' : Fin n.succ) {r : Fin n} (hr : r ≠ j) :
    splitRow j t' r = t.succAbove r := by
  apply Fin.ext
  rw [val_splitRow_of_ne t' hr, val_succAbove']
  have : (r : ℕ) ≠ j := fun h => hr (Fin.ext h)
  split_ifs <;> omega

/-- A decoration of the split row goes to the row chosen for it. -/
theorem splitRow_self (j : Fin n) (t : Fin n.succ) : splitRow j t j = t := by
  simp [splitRow]

/-- Of the two rows that replace a split row, each is the image of the split row under the
insertion of the other. -/
theorem succAbove_eq_of_split {j : Fin n} {s t : Fin n.succ}
    (h : (s = j.castSucc ∧ t = j.succ) ∨ (s = j.succ ∧ t = j.castSucc)) :
    s.succAbove j = t := by
  apply Fin.ext
  rw [val_succAbove']
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Splitting the row `j` in the rows `s` and `t` moves the rows as the insertion of the row `t`
does, the split row itself going to `s`. -/
theorem splitRow_eq_succAbove_of_split {j : Fin n} {s t : Fin n.succ}
    (h : (s = j.castSucc ∧ t = j.succ) ∨ (s = j.succ ∧ t = j.castSucc)) (r : Fin n) :
    splitRow j s r = t.succAbove r := by
  by_cases hr : r = j
  · rw [hr, splitRow_self, succAbove_eq_of_split (s := t) (t := s) (by tauto)]
  · exact splitRow_eq_succAbove (by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp) s hr

/-- The grid diagram `G'` arises from `G` by splitting the column `c` in the two columns `cO` and
`cX`, which receive the `O` and the `X` of the column `c`, and inserting at the level `q` a new
row with its `O` in the column `cX` and its `X` in the column `cO`; the new row may lie at any
level. -/
def IsColSplit (G : Diagram n) (G' : Diagram n.succ) (c : Fin n) (q cO cX : Fin n.succ) : Prop :=
  ((cO = c.castSucc ∧ cX = c.succ) ∨ (cO = c.succ ∧ cX = c.castSucc)) ∧
    (∀ a : Fin n, G'.O (splitRow c cO a) = q.succAbove (G.O a)) ∧
    (∀ a : Fin n, G'.X (splitRow c cX a) = q.succAbove (G.X a)) ∧
    G'.O cX = q ∧ G'.X cO = q

/-- A split of a column whose new row lies next to the `O` of the split column is a labelled
stabilization. -/
theorem IsColSplit.isLabelledStabilization_of_O {l : ℕ} {G : Diagram n} {G' : Diagram n.succ}
    {c : Fin n} {q cO cX : Fin n.succ} (h : G.IsColSplit G' c q cO cX)
    (hq : q = (G.O c).castSucc ∨ q = (G.O c).succ) {lab : Fin n → Fin l}
    {lab' : Fin n.succ → Fin l} (hrest : ∀ a, a ≠ c → lab' (splitRow c cO a) = lab a)
    (hO : lab' cO = lab c) (hX : lab' cX = lab c) : G.IsLabelledStabilization lab G' lab' := by
  obtain ⟨hc, hOa, hXa, hqO, hqX⟩ := h
  have hc' : (cX = c.castSucc ∧ cO = c.succ) ∨ (cX = c.succ ∧ cO = c.castSucc) := by tauto
  have hcv : (cO : ℕ) = c ∨ (cO : ℕ) = c + 1 := by
    rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
  have hqv : (q : ℕ) = G.O c ∨ (q : ℕ) = G.O c + 1 := by
    rcases hq with h1 | h1 <;> simp [h1]
  have hr : (q = (G.O c).castSucc ∧ q.succAbove (G.O c) = (G.O c).succ) ∨
      (q = (G.O c).succ ∧ q.succAbove (G.O c) = (G.O c).castSucc) := by
    rcases hq with h1 | h1
    · exact Or.inl ⟨h1, by rw [h1, Fin.succAbove_castSucc_self]⟩
    · exact Or.inr ⟨h1, by rw [h1, Fin.succAbove_succ_self]⟩
  have hr' : (q.succAbove (G.O c) = (G.O c).castSucc ∧ q = (G.O c).succ) ∨
      (q.succAbove (G.O c) = (G.O c).succ ∧ q = (G.O c).castSucc) := by tauto
  have hcXO : cO.succAbove c = cX := succAbove_eq_of_split hc
  have hcOX : cX.succAbove c = cO := succAbove_eq_of_split hc'
  refine ⟨G.O c, cO, q, q.succAbove (G.O c), hr, ⟨c, Or.inl rfl, ?_⟩, fun i => ?_, fun i => ?_,
    ?_, hqX, fun i => ?_, ?_⟩
  · rw [hcXO]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · by_cases hi : i = c
    · rw [hi, hcXO, hqO, splitRow_self]
    · rw [← splitRow_eq_succAbove hcv cO hi, hOa,
        splitRow_eq_succAbove hqv q (fun e => hi (G.O.injective e))]
  · rw [← splitRow_eq_succAbove_of_split hc', hXa, splitRow_eq_succAbove_of_split hr']
  · rw [← hcOX, ← splitRow_eq_succAbove_of_split hc, hOa]
  · by_cases hi : i = c
    · rw [hi, hcXO, hX]
    · rw [← splitRow_eq_succAbove hcv cO hi, hrest i hi]
  · rw [symm_apply_apply, hO]

/-- A split of a column whose new row lies next to the `X` of the split column is a labelled
stabilization, if the labels are constant on the components of the diagram. -/
theorem IsColSplit.isLabelledStabilization_of_X {l : ℕ} {G : Diagram n} {G' : Diagram n.succ}
    {c : Fin n} {q cO cX : Fin n.succ} (h : G.IsColSplit G' c q cO cX)
    (hq : q = (G.X c).castSucc ∨ q = (G.X c).succ) {lab : Fin n → Fin l}
    {lab' : Fin n.succ → Fin l} (hlab : ∀ a, lab (G.next a) = lab a)
    (hrest : ∀ a, a ≠ c → lab' (splitRow c cO a) = lab a)
    (hO : lab' cO = lab c) (hX : lab' cX = lab c) : G.IsLabelledStabilization lab G' lab' := by
  obtain ⟨hc, hOa, hXa, hqO, hqX⟩ := h
  have hc' : (cX = c.castSucc ∧ cO = c.succ) ∨ (cX = c.succ ∧ cO = c.castSucc) := by tauto
  have hcv : (cX : ℕ) = c ∨ (cX : ℕ) = c + 1 := by
    rcases hc with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp [h1]
  have hqv : (q : ℕ) = G.X c ∨ (q : ℕ) = G.X c + 1 := by
    rcases hq with h1 | h1 <;> simp [h1]
  have hr : (q.succAbove (G.X c) = (G.X c).castSucc ∧ q = (G.X c).succ) ∨
      (q.succAbove (G.X c) = (G.X c).succ ∧ q = (G.X c).castSucc) := by
    rcases hq with h1 | h1
    · exact Or.inr ⟨by rw [h1, Fin.succAbove_castSucc_self], h1⟩
    · exact Or.inl ⟨by rw [h1, Fin.succAbove_succ_self], h1⟩
  have hcXO : cO.succAbove c = cX := succAbove_eq_of_split hc
  have hcOX : cX.succAbove c = cO := succAbove_eq_of_split hc'
  refine ⟨G.X c, cX, q.succAbove (G.X c), q, hr, ⟨c, Or.inr rfl, ?_⟩, fun i => ?_, fun i => ?_,
    hqO, ?_, fun i => ?_, ?_⟩
  · rw [hcOX]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [← splitRow_eq_succAbove_of_split hc, hOa, splitRow_eq_succAbove_of_split hr]
  · by_cases hi : i = c
    · rw [hi, hcOX, hqX, splitRow_self]
    · rw [← splitRow_eq_succAbove hcv cX hi, hXa,
        splitRow_eq_succAbove hqv q (fun e => hi (G.X.injective e))]
  · rw [← hcXO, ← splitRow_eq_succAbove_of_split hc', hXa]
  · by_cases hi : i = c
    · rw [hi, hcOX, hO]
    · rw [← splitRow_eq_succAbove hcv cO hi, hrest i hi]
  · rw [hX, ← hlab (G.O.symm (G.X c)), next_O_symm, symm_apply_apply]

/-- Two adjacent positions `s` and `t` of a circle and two further positions `u` and `v`: the one
pair lies on one arc of the other. -/
theorem onOneArc_of_split {c : Fin n} {s t u v : Fin n.succ}
    (h : (s = c.castSucc ∧ t = c.succ) ∨ (s = c.succ ∧ t = c.castSucc))
    (hus : u ≠ s) (hut : u ≠ t) (hvs : v ≠ s) (hvt : v ≠ t) (huv : u ≠ v) :
    OnOneArc s t u v ∧ OnOneArc u v s t := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [OnOneArc, InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc] at * <;> omega

/-- The new row of a split of a column may be moved to any level that lies on the same side of
each of the two decorations of the split column: the two diagrams are joined by commutations of
rows, which keep the labels of the columns. -/
theorem IsColSplit.exists_lMoveEquiv {l : ℕ} {G : Diagram n} {G' : Diagram n.succ} {c : Fin n}
    {q cO cX : Fin n.succ} (h : G.IsColSplit G' c q cO cX) (lab' : Fin n.succ → Fin l)
    (q' : Fin n.succ) (hqO : (q' : ℕ) ≤ G.O c ↔ (q : ℕ) ≤ G.O c)
    (hqX : (q' : ℕ) ≤ G.X c ↔ (q : ℕ) ≤ G.X c) :
    ∃ G'' : Diagram n.succ, G.IsColSplit G'' c q' cO cX ∧ G''.LMoveEquiv lab' G' lab' := by
  obtain ⟨hc, hOa, hXa, hqO', hqX'⟩ := h
  have hc' : (cX = c.castSucc ∧ cO = c.succ) ∨ (cX = c.succ ∧ cO = c.castSucc) := by tauto
  set σ : Perm (Fin n.succ) := (finSuccEquiv' q).trans (finSuccEquiv' q').symm with hσ
  have hσq : σ q = q' := by simp [hσ]
  have hσs : ∀ r, σ (q.succAbove r) = q'.succAbove r := fun r => by simp [hσ]
  have hnext : (⟨σ * G'.O, σ * G'.X, fun i e => G'.O_ne_X i (σ.injective e)⟩ :
      Diagram n.succ).next = G'.next := by
    simp only [next, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  refine ⟨⟨σ * G'.O, σ * G'.X, fun i e => G'.O_ne_X i (σ.injective e)⟩,
    ⟨hc, fun a => ?_, fun a => ?_, ?_, ?_⟩, ?_⟩
  · show σ (G'.O (splitRow c cO a)) = _
    rw [hOa, hσs]
  · show σ (G'.X (splitRow c cX a)) = _
    rw [hXa, hσs]
  · show σ (G'.O cX) = q'
    rw [hqO', hσq]
  · show σ (G'.X cO) = q'
    rw [hqX', hσq]
  · refine lMoveEquiv_of_next_eq lab' hnext fun c₁ c₂ harc => ?_
    rw [hnext] at harc
    show σ (G'.O c₁) < σ (G'.O c₂) ↔ G'.O c₁ < G'.O c₂
    -- the columns of `G'` and the columns the link reaches from them
    have hO1 : ∀ a, G'.O (cX.succAbove a) = q.succAbove (G.O a) := fun a => by
      rw [← splitRow_eq_succAbove_of_split hc, hOa]
    have hn0 : G'.next cX = cO := by
      rw [next_apply, symm_apply_eq, hqO', hqX']
    have hn1 : ∀ a, G'.next (cX.succAbove a) = cO.succAbove (G.next a) := fun a => by
      rw [next_apply, symm_apply_eq, hO1, ← splitRow_eq_succAbove_of_split hc', hXa, next_apply,
        apply_symm_apply]
    have hcOX : cX.succAbove c = cO := succAbove_eq_of_split hc'
    have hcXO : cO.succAbove c = cX := succAbove_eq_of_split hc
    -- the new row is compared in the same way, in both diagrams, with the old rows that it
    -- cannot be exchanged with
    have key : ∀ a, ¬ (OnOneArc cX cO (cX.succAbove a) (cO.succAbove (G.next a)) ∧
        OnOneArc (cX.succAbove a) (cO.succAbove (G.next a)) cX cO) →
        ((q' : ℕ) ≤ G.O a ↔ (q : ℕ) ≤ G.O a) := by
      intro a ha
      by_cases h1 : a = c
      · rw [h1]
        exact hqO
      by_cases h2 : G.next a = c
      · have : G.O a = G.X c := by rw [← h2, next_apply, apply_symm_apply]
        rw [this]
        exact hqX
      · refine absurd (onOneArc_of_split hc' (Fin.succAbove_ne _ _) ?_ ?_ (Fin.succAbove_ne _ _) ?_)
          ha
        · rw [← hcOX]
          exact fun e => h1 (Fin.succAbove_right_injective e)
        · rw [← hcXO]
          exact fun e => h2 (Fin.succAbove_right_injective e)
        · rw [← hn1]
          exact (G'.next_ne _).symm
    have hlt : ∀ (p : Fin n.succ) (r : Fin n), p < p.succAbove r ↔ (p : ℕ) ≤ r := fun p r => by
      rw [Fin.lt_def, val_succAbove']
      split_ifs <;> omega
    have hgt : ∀ (p : Fin n.succ) (r : Fin n), p.succAbove r < p ↔ ¬ (p : ℕ) ≤ r := fun p r => by
      rw [Fin.lt_def, val_succAbove']
      split_ifs <;> omega
    rcases Fin.eq_self_or_eq_succAbove cX c₁ with h₁ | ⟨a₁, h₁⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove cX c₂ with h₂ | ⟨a₂, h₂⟩ <;> rw [h₁, h₂] at harc ⊢
    · simp
    · rw [hn0, hn1] at harc
      rw [hqO', hO1, hσq, hσs, hlt, hlt]
      exact key a₂ fun e => harc e.1
    · rw [hn0, hn1] at harc
      rw [hqO', hO1, hσq, hσs, hgt, hgt]
      exact not_congr (key a₁ fun e => harc e.2)
    · rw [hO1, hO1, hσs, hσs, Fin.succAbove_lt_succAbove_iff, Fin.succAbove_lt_succAbove_iff]

/-- A split of a column with the new row at any level is a sequence of labelled grid moves, if
the two columns that replace the split column carry its label and the other columns keep
theirs: a stabilization, then commutations of rows. -/
theorem IsColSplit.lMoveEquiv {l : ℕ} {G : Diagram n} {G' : Diagram n.succ} {c : Fin n}
    {q cO cX : Fin n.succ} (h : G.IsColSplit G' c q cO cX) {lab : Fin n → Fin l}
    {lab' : Fin n.succ → Fin l} (hlab : ∀ a, lab (G.next a) = lab a)
    (hrest : ∀ a, a ≠ c → lab' (splitRow c cO a) = lab a) (hO : lab' cO = lab c)
    (hX : lab' cX = lab c) : G.LMoveEquiv lab G' lab' := by
  -- a level next to a decoration of the split column, on the same side of both as the new row
  obtain ⟨q', hq', hqO, hqX⟩ : ∃ q' : Fin n.succ,
      ((q' = (G.O c).castSucc ∨ q' = (G.O c).succ) ∨
        (q' = (G.X c).castSucc ∨ q' = (G.X c).succ)) ∧
      ((q' : ℕ) ≤ G.O c ↔ (q : ℕ) ≤ G.O c) ∧ ((q' : ℕ) ≤ G.X c ↔ (q : ℕ) ≤ G.X c) := by
    have hne : (G.O c : ℕ) ≠ G.X c := fun e => G.O_ne_X c (Fin.ext e)
    by_cases h1 : (q : ℕ) ≤ G.O c
    · by_cases h2 : (q : ℕ) ≤ G.X c ∧ (G.X c : ℕ) ≤ G.O c
      · refine ⟨(G.X c).castSucc, Or.inr (Or.inl rfl), ?_, ?_⟩ <;> rw [Fin.val_castSucc] <;> omega
      · refine ⟨(G.O c).castSucc, Or.inl (Or.inl rfl), ?_, ?_⟩ <;> rw [Fin.val_castSucc] <;> omega
    · by_cases h2 : (q : ℕ) ≤ G.X c ∨ (G.X c : ℕ) ≤ G.O c
      · refine ⟨(G.O c).succ, Or.inl (Or.inr rfl), ?_, ?_⟩ <;> rw [Fin.val_succ] <;> omega
      · refine ⟨(G.X c).succ, Or.inr (Or.inr rfl), ?_, ?_⟩ <;> rw [Fin.val_succ] <;> omega
  obtain ⟨G'', hG'', hmove⟩ := h.exists_lMoveEquiv lab' q' hqO hqX
  refine LMoveEquiv.trans (LMoveEquiv.of_stabilization ?_) hmove
  rcases hq' with hq' | hq'
  · exact hG''.isLabelledStabilization_of_O hq' hrest hO hX
  · exact hG''.isLabelledStabilization_of_X hq' hlab hrest hO hX

end Diagram

end Grid
