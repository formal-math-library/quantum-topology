/-
Sliding the new column of a stabilized grid diagram along the split row.
-/
import Canon.Lemmas.Grid.Swap
import Mathlib.Logic.Relation

/-!
# Every stabilization from a stabilization next to an `X`

A stabilization of a grid diagram `G` splits a row `j` in two and inserts a new column, whose `O`
and `X` lie in the two new rows, at any position.  For a fixed row and a fixed order of the two
new rows, the diagrams obtained for the different positions of the new column differ only by that
position.  The two decorations of the new column lie in adjacent rows, so the new column commutes
with every column that has no decoration in these two rows, that is, with every column other than
those of the `O` and the `X` of the row `j`; and moving the last column to the front is a cyclic
permutation.  Walking the new column along the row, to the side on which it does not meet the
column of the `O`, one reaches the column of the `X`.

## Main results

* `Grid.Diagram.IsStabilization.exists_isStabilizationX`: every stabilization is obtained from a
  stabilization next to an `X` by commutations of columns and cyclic permutations.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The grid diagram `D`, of grid number `n + 1`, is `G` with the row `j` split in two and a new
column inserted at the position `q`: the `O` of the row `j` goes to the row `rO` and its `X` to the
row `rX`, the other decorations keep their places, and the new column has its `O` in the row `rX`
and its `X` in the row `rO`. -/
def IsSplitAt (G : Diagram n) (j : Fin n) (rO rX q : Fin n.succ) (D : Diagram n.succ) : Prop :=
  (∀ i : Fin n, D.O (q.succAbove i) = splitRow j rO (G.O i)) ∧
    (∀ i : Fin n, D.X (q.succAbove i) = splitRow j rX (G.X i)) ∧ D.O q = rX ∧ D.X q = rO

/-- The number of the row to which a decoration of the row `r` goes when the row `j` is split:
the number of `t` for `r = j`, the number of `r` for `r` below `j`, and one more for `r` above
`j`. -/
private theorem val_splitRow (j : Fin n) (t : Fin n.succ) (r : Fin n) :
    (splitRow j t r : ℕ) =
      if (r : ℕ) = j then (t : ℕ) else if (r : ℕ) < j then (r : ℕ) else r + 1 := by
  unfold splitRow
  by_cases h : r = j
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]
    by_cases h' : r < j
    · rw [if_pos h', if_pos (Fin.lt_def.mp h'), Fin.val_castSucc]
    · rw [if_neg h', if_neg (fun h'' => h' (Fin.lt_def.mpr h'')), Fin.val_succ]

/-- The numbers of the two new rows are `j` and `j + 1`, in one of the two orders. -/
private theorem val_of_rows {j : Fin n} {rO rX : Fin n.succ}
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) :
    ((rO : ℕ) = j ∧ (rX : ℕ) = j + 1) ∨ ((rO : ℕ) = j + 1 ∧ (rX : ℕ) = j) := by
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1, Fin.val_castSucc], by rw [h2, Fin.val_succ]⟩
  · exact Or.inr ⟨by rw [h1, Fin.val_succ], by rw [h2, Fin.val_castSucc]⟩

/-- Splitting a row is injective on the rows when the row itself goes to one of the two new
rows. -/
private theorem splitRow_injective {j : Fin n} {t : Fin n.succ}
    (ht : (t : ℕ) = j ∨ (t : ℕ) = j + 1) : Function.Injective (splitRow j t) := by
  intro r r' h
  have h' := congrArg Fin.val h
  rw [val_splitRow, val_splitRow] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

/-- A function on `Fin (n + 1)` that is injective on the complement of a point `q`, and takes at
`q` a value that it does not take elsewhere, is a permutation. -/
private noncomputable def insertPerm (q : Fin n.succ) (x : Fin n.succ) (g : Fin n → Fin n.succ)
    (hg : Function.Injective g) (hx : ∀ i, g i ≠ x) : Equiv.Perm (Fin n.succ) :=
  Equiv.ofBijective (Fin.insertNth q x g) (Finite.injective_iff_bijective.mp (by
    intro a b hab
    rcases Fin.eq_self_or_eq_succAbove q a with ha | ⟨i, ha⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove q b with hb | ⟨i', hb⟩
    · rw [ha, hb]
    · rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
      exact absurd hab.symm (hx i')
    · rw [ha, hb, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
      exact absurd hab (hx i)
    · rw [ha, hb, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hab
      rw [ha, hb, hg hab]))

/-- The permutation built from a value at `q` and the values elsewhere takes the value at `q`. -/
private theorem insertPerm_apply_same (q : Fin n.succ) (x : Fin n.succ) (g : Fin n → Fin n.succ)
    (hg : Function.Injective g) (hx : ∀ i, g i ≠ x) : insertPerm q x g hg hx q = x := by
  unfold insertPerm
  rw [Equiv.ofBijective_apply, Fin.insertNth_apply_same]

/-- The permutation built from a value at `q` and the values elsewhere takes the values
elsewhere. -/
private theorem insertPerm_apply_succAbove (q : Fin n.succ) (x : Fin n.succ)
    (g : Fin n → Fin n.succ) (hg : Function.Injective g) (hx : ∀ i, g i ≠ x) (i : Fin n) :
    insertPerm q x g hg hx (q.succAbove i) = g i := by
  unfold insertPerm
  rw [Equiv.ofBijective_apply, Fin.insertNth_apply_succAbove]

/-- For each order of the two new rows and each position of the new column there is a diagram
with the row `j` split and the new column at that position. -/
theorem exists_isSplitAt (G : Diagram n) (j : Fin n) {rO rX : Fin n.succ}
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) (q : Fin n.succ) :
    ∃ D : Diagram n.succ, G.IsSplitAt j rO rX q D := by
  have hv := val_of_rows hr
  have hOinj : Function.Injective fun i => splitRow j rO (G.O i) :=
    (splitRow_injective (by omega)).comp G.O.injective
  have hXinj : Function.Injective fun i => splitRow j rX (G.X i) :=
    (splitRow_injective (by omega)).comp G.X.injective
  have hOne : ∀ i, splitRow j rO (G.O i) ≠ rX := fun i h => by
    have h' := congrArg Fin.val h
    rw [val_splitRow] at h'
    split_ifs at h' <;> omega
  have hXne : ∀ i, splitRow j rX (G.X i) ≠ rO := fun i h => by
    have h' := congrArg Fin.val h
    rw [val_splitRow] at h'
    split_ifs at h' <;> omega
  refine ⟨⟨insertPerm q rX _ hOinj hOne, insertPerm q rO _ hXinj hXne, fun a => ?_⟩,
    fun i => insertPerm_apply_succAbove q rX _ hOinj hOne i,
    fun i => insertPerm_apply_succAbove q rO _ hXinj hXne i,
    insertPerm_apply_same q rX _ hOinj hOne, insertPerm_apply_same q rO _ hXinj hXne⟩
  rcases Fin.eq_self_or_eq_succAbove q a with rfl | ⟨i, rfl⟩
  · rw [insertPerm_apply_same, insertPerm_apply_same]
    intro h
    have h' := congrArg Fin.val h
    omega
  · rw [insertPerm_apply_succAbove, insertPerm_apply_succAbove]
    intro h
    have h' := congrArg Fin.val h
    have hne : (G.O i : ℕ) ≠ G.X i := fun h'' => G.O_ne_X i (Fin.ext h'')
    rw [val_splitRow, val_splitRow] at h'
    split_ifs at h' <;> omega

/-- A diagram is determined by the row that is split, the two new rows and the position of the
new column. -/
theorem IsSplitAt.eq {G : Diagram n} {j : Fin n} {rO rX q : Fin n.succ} {D D' : Diagram n.succ}
    (hD : G.IsSplitAt j rO rX q D) (hD' : G.IsSplitAt j rO rX q D') : D = D' := by
  refine Diagram.ext (Equiv.ext fun a => ?_) (Equiv.ext fun a => ?_)
  · rcases Fin.eq_self_or_eq_succAbove q a with ha | ⟨i, ha⟩
    · rw [ha, hD.2.2.1, hD'.2.2.1]
    · rw [ha, hD.1 i, hD'.1 i]
  · rcases Fin.eq_self_or_eq_succAbove q a with ha | ⟨i, ha⟩
    · rw [ha, hD.2.2.2, hD'.2.2.2]
    · rw [ha, hD.2.1 i, hD'.2.1 i]

/-- Two permutations of `Fin (n + 1)` that take the same values on the old columns and on the new
column, the new column standing at two consecutive positions, differ by the exchange of these
two positions. -/
private theorem eq_mul_swap_of_succAbove {σ σ' : Equiv.Perm (Fin n.succ)} {g : Fin n → Fin n.succ}
    {x q q' : Fin n.succ} (h : ∀ i, σ (q.succAbove i) = g i) (hx : σ q = x)
    (h' : ∀ i, σ' (q'.succAbove i) = g i) (hx' : σ' q' = x) (hq : (q : ℕ) + 1 = q') :
    σ' = σ * Equiv.swap q q' := by
  have hqq' : q < q' := Fin.lt_def.mpr (by omega)
  ext a
  rw [Equiv.Perm.mul_apply]
  congr 1
  rcases Fin.eq_self_or_eq_succAbove q' a with ha | ⟨i, ha⟩
  · rw [ha, Equiv.swap_apply_right, hx', hx]
  · rw [ha, h' i]
    by_cases hi : (i : ℕ) = q
    · have h1 : q'.succAbove i = q := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega))]
        exact Fin.ext (by rw [Fin.val_castSucc, hi])
      have h2 : q.succAbove i = q' := by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))]
        exact Fin.ext (by rw [Fin.val_succ, hi, hq])
      rw [h1, Equiv.swap_apply_left, ← h2, h i]
    · have h1 : q'.succAbove i = q.succAbove i := by
        rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)),
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega))]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega)),
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))]
      have h2 : q.succAbove i ≠ q := Fin.succAbove_ne q i
      have h3 : q.succAbove i ≠ q' := h1 ▸ Fin.succAbove_ne q' i
      rw [h1, Equiv.swap_apply_of_ne_of_ne h2 h3, h i]

/-- The two decorations of a column that has none in the two new rows lie on one of the two arcs
cut out by the decorations of the new column, and conversely. -/
private theorem onOneArc_of_rows {a b c d : Fin n.succ} {m : ℕ}
    (hab : ((a : ℕ) = m ∧ (b : ℕ) = m + 1) ∨ ((a : ℕ) = m + 1 ∧ (b : ℕ) = m))
    (hc : (c : ℕ) ≠ m ∧ (c : ℕ) ≠ m + 1) (hd : (d : ℕ) ≠ m ∧ (d : ℕ) ≠ m + 1)
    (hcd : (c : ℕ) ≠ d) : OnOneArc a b c d ∧ OnOneArc c d a b := by
  simp only [OnOneArc, InOpenArc, Fin.lt_def]
  omega

/-- Moving the new column one step to the right, across a column `k` that has no decoration in
the split row, is a commutation of columns, and so is moving it back. -/
theorem IsSplitAt.isColumnCommutation {G : Diagram n} {j : Fin n} {rO rX q q' : Fin n.succ}
    {D D' : Diagram n.succ}
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
    (hD : G.IsSplitAt j rO rX q D) (hD' : G.IsSplitAt j rO rX q' D') (hq : (q : ℕ) + 1 = q')
    (k : Fin n) (hk : (k : ℕ) = q) (hkO : G.O k ≠ j) (hkX : G.X k ≠ j) :
    D.IsColumnCommutation D' ∧ D'.IsColumnCommutation D := by
  have hv := val_of_rows hr
  have hqq' : q < q' := Fin.lt_def.mpr (by omega)
  have hO : D'.O = D.O * Equiv.swap q q' :=
    eq_mul_swap_of_succAbove hD.1 hD.2.2.1 hD'.1 hD'.2.2.1 hq
  have hX : D'.X = D.X * Equiv.swap q q' :=
    eq_mul_swap_of_succAbove hD.2.1 hD.2.2.2 hD'.2.1 hD'.2.2.2 hq
  have hO' : D.O = D'.O * Equiv.swap q q' := by rw [hO, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hX' : D.X = D'.X * Equiv.swap q q' := by rw [hX, mul_assoc, Equiv.swap_mul_self, mul_one]
  have h1 : q.succAbove k = q' := by
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))]
    exact Fin.ext (by rw [Fin.val_succ, hk, hq])
  have h2 : q'.succAbove k = q := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega))]
    exact Fin.ext (by rw [Fin.val_castSucc, hk])
  have hkO' : (G.O k : ℕ) ≠ j := fun h => hkO (Fin.ext h)
  have hkX' : (G.X k : ℕ) ≠ j := fun h => hkX (Fin.ext h)
  have hOX : (G.O k : ℕ) ≠ G.X k := fun h => G.O_ne_X k (Fin.ext h)
  have hc : ((splitRow j rO (G.O k) : Fin n.succ) : ℕ) ≠ j ∧
      ((splitRow j rO (G.O k) : Fin n.succ) : ℕ) ≠ j + 1 := by
    rw [val_splitRow]
    split_ifs <;> omega
  have hd : ((splitRow j rX (G.X k) : Fin n.succ) : ℕ) ≠ j ∧
      ((splitRow j rX (G.X k) : Fin n.succ) : ℕ) ≠ j + 1 := by
    rw [val_splitRow]
    split_ifs <;> omega
  have hcd : ((splitRow j rO (G.O k) : Fin n.succ) : ℕ) ≠ (splitRow j rX (G.X k) : Fin n.succ) := by
    rw [val_splitRow, val_splitRow]
    split_ifs <;> omega
  have harc := onOneArc_of_rows (a := rX) (b := rO) (m := j) (by omega) hc hd hcd
  refine ⟨⟨q, q', hqq', by omega, ?_, hO, hX⟩, ⟨q, q', hqq', by omega, ?_, hO', hX'⟩⟩
  · rw [hD.2.2.1, hD.2.2.2, ← h1, hD.1 k, hD.2.1 k]
    exact harc.1
  · rw [hD'.2.2.1, hD'.2.2.2, ← h2, hD'.1 k, hD'.2.1 k]
    exact harc.2

/-- Two permutations of `Fin (n + 1)` that take the same values on the old columns and on the new
column, the new column standing last for the first and first for the second, differ by cyclic
permutations of the columns. -/
theorem eq_finCycle_mul_of_succAbove {σ σ' : Equiv.Perm (Fin n.succ)}
    {g : Fin n → Fin n.succ} {x : Fin n.succ} (h : ∀ i, σ ((Fin.last n).succAbove i) = g i)
    (hx : σ (Fin.last n) = x) (h' : ∀ i, σ' ((0 : Fin n.succ).succAbove i) = g i)
    (hx' : σ' 0 = x) :
    σ' = finCycle 0 * σ * finCycle (Fin.last n) ∧ σ = finCycle 0 * σ' * finCycle 1 := by
  constructor
  · ext a
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, finCycle_apply, finCycle_apply, add_zero]
    congr 1
    rcases Fin.eq_self_or_eq_succAbove 0 a with ha | ⟨i, ha⟩
    · rw [ha, hx', zero_add, hx]
    · rw [ha, h' i, ← h i, Fin.succAbove_zero, Fin.succAbove_last]
      congr 1
      apply Fin.ext
      rw [Fin.val_add, Fin.val_succ, Fin.val_last, Fin.val_castSucc,
        show (i : ℕ) + 1 + n = i + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  · ext a
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, finCycle_apply, finCycle_apply, add_zero]
    congr 1
    rcases Fin.eq_self_or_eq_succAbove (Fin.last n) a with ha | ⟨i, ha⟩
    · rw [ha, hx, Fin.last_add_one, hx']
    · rw [ha, h i, ← h' i, Fin.succAbove_zero, Fin.succAbove_last, Fin.coeSucc_eq_succ]

/-- Moving the new column from the far right to the far left is a cyclic permutation, and so is
moving it back. -/
theorem IsSplitAt.isCyclicPermutation {G : Diagram n} {j : Fin n} {rO rX : Fin n.succ}
    {D D' : Diagram n.succ} (hD : G.IsSplitAt j rO rX (Fin.last n) D)
    (hD' : G.IsSplitAt j rO rX 0 D') :
    D.IsCyclicPermutation D' ∧ D'.IsCyclicPermutation D := by
  have hO := eq_finCycle_mul_of_succAbove hD.1 hD.2.2.1 hD'.1 hD'.2.2.1
  have hX := eq_finCycle_mul_of_succAbove hD.2.1 hD.2.2.2 hD'.2.1 hD'.2.2.2
  exact ⟨⟨0, Fin.last n, hO.1, hX.1⟩, ⟨0, 1, hO.2, hX.2⟩⟩

/-- One step of the walk of the new column: a commutation of columns or a cyclic permutation. -/
private def SlideStep (A B : Diagram n) : Prop :=
  A.IsColumnCommutation B ∨ A.IsCyclicPermutation B

/-- Two diagrams are joined when each is obtained from the other by finitely many commutations of
columns and cyclic permutations. -/
private def Joined (A B : Diagram n) : Prop :=
  Relation.ReflTransGen SlideStep A B ∧ Relation.ReflTransGen SlideStep B A

/-- A diagram is joined to itself. -/
private theorem Joined.refl (A : Diagram n) : Joined A A :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- Being joined is transitive. -/
private theorem Joined.trans {A B C : Diagram n} (h : Joined A B) (h' : Joined B C) :
    Joined A C :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- Two diagrams that differ by a commutation of columns in both directions are joined. -/
private theorem Joined.of_isColumnCommutation {A B : Diagram n}
    (h : A.IsColumnCommutation B ∧ B.IsColumnCommutation A) : Joined A B :=
  ⟨Relation.ReflTransGen.single (Or.inl h.1), Relation.ReflTransGen.single (Or.inl h.2)⟩

/-- Two diagrams that differ by a cyclic permutation in both directions are joined. -/
private theorem Joined.of_isCyclicPermutation {A B : Diagram n}
    (h : A.IsCyclicPermutation B ∧ B.IsCyclicPermutation A) : Joined A B :=
  ⟨Relation.ReflTransGen.single (Or.inr h.1), Relation.ReflTransGen.single (Or.inr h.2)⟩

/-- Moving the new column to the right across `m` columns that have no decoration in the split
row joins the two diagrams. -/
private theorem IsSplitAt.joined_of_add {G : Diagram n} {j : Fin n} {rO rX : Fin n.succ}
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) :
    ∀ (m : ℕ) {q q' : Fin n.succ} {D D' : Diagram n.succ}, G.IsSplitAt j rO rX q D →
      G.IsSplitAt j rO rX q' D' → (q : ℕ) + m = q' →
      (∀ k : Fin n, (q : ℕ) ≤ k → (k : ℕ) < q' → G.O k ≠ j ∧ G.X k ≠ j) → Joined D D'
  | 0, q, q', D, D', hD, hD', hq, _ => by
    have hqq' : q = q' := Fin.ext (by omega)
    subst hqq'
    rw [hD.eq hD']
    exact Joined.refl _
  | m + 1, q, q', D, D', hD, hD', hq, hav => by
    have hlt : (q : ℕ) < n := by
      have := q'.is_lt
      omega
    obtain ⟨D₁, hD₁⟩ := exists_isSplitAt G j hr (Fin.succ ⟨q, hlt⟩)
    have hk := hav ⟨q, hlt⟩ (le_refl _) (by rw [← hq]; exact Nat.lt_add_of_pos_right (by omega))
    have hstep := hD.isColumnCommutation hr hD₁ (by rw [Fin.val_succ]) ⟨q, hlt⟩ rfl hk.1 hk.2
    have hval : ((Fin.succ ⟨q, hlt⟩ : Fin n.succ) : ℕ) = q + 1 := rfl
    have hrest := IsSplitAt.joined_of_add hr m hD₁ hD' (by rw [hval]; omega)
      fun k h1 h2 => hav k (by rw [hval] at h1; omega) h2
    exact (Joined.of_isColumnCommutation hstep).trans hrest

/-- **Every stabilization comes from a stabilization next to an `X`.**  Every stabilization `G'`
of `G`, with its new column at any position, is obtained from a stabilization of `G` in which the
new column stands next to the column of the `X` of the split row by finitely many commutations of
adjacent columns and cyclic permutations: the new column walks along the split row, to the side
on which the column of the `O` of that row is not in its way, around the diagram if need be. -/
theorem IsStabilization.exists_isStabilizationX {G : Diagram n} {G' : Diagram n.succ}
    (h : G.IsStabilization G') :
    ∃ G'' : Diagram n.succ, G.IsStabilizationX G'' ∧
      Relation.ReflTransGen
        (fun A B : Diagram n.succ => A.IsColumnCommutation B ∨ A.IsCyclicPermutation B) G'' G' := by
  obtain ⟨j, p, rO, rX, hr, hO, hX, hOp, hXp⟩ := h
  have hG' : G.IsSplitAt j rO rX p G' := ⟨hO, hX, hOp, hXp⟩
  obtain ⟨x, hXc⟩ : ∃ x, G.X x = j := ⟨G.X.symm j, G.X.apply_symm_apply j⟩
  obtain ⟨o, hOc⟩ : ∃ o, G.O o = j := ⟨G.O.symm j, G.O.apply_symm_apply j⟩
  have hox : (o : ℕ) ≠ x := fun h => G.O_ne_X o (by rw [hOc, Fin.ext h, hXc])
  have hav : ∀ k : Fin n, (k : ℕ) ≠ o → (k : ℕ) ≠ x → G.O k ≠ j ∧ G.X k ≠ j := fun k h1 h2 =>
    ⟨fun h => h1 (congrArg Fin.val (G.O.injective (h.trans hOc.symm))),
      fun h => h2 (congrArg Fin.val (G.X.injective (h.trans hXc.symm)))⟩
  have hx := x.is_lt
  have hp := p.is_lt
  -- the two stabilizations next to the `X`: just before its column and just after it
  obtain ⟨Db, hDb⟩ := exists_isSplitAt G j hr x.castSucc
  obtain ⟨Da, hDa⟩ := exists_isSplitAt G j hr x.succ
  have hXb : G.IsStabilizationX Db :=
    ⟨j, x.castSucc, rO, rX, hr, ⟨x, hXc, Or.inl (by
      rw [Fin.succAbove_castSucc_self, Fin.val_castSucc, Fin.val_succ])⟩,
      hDb.1, hDb.2.1, hDb.2.2.1, hDb.2.2.2⟩
  have hXa : G.IsStabilizationX Da :=
    ⟨j, x.succ, rO, rX, hr, ⟨x, hXc, Or.inr (by
      rw [Fin.succAbove_succ_self, Fin.val_castSucc, Fin.val_succ])⟩,
      hDa.1, hDa.2.1, hDa.2.2.1, hDa.2.2.2⟩
  -- the new column at the far right and at the far left
  obtain ⟨Dl, hDl⟩ := exists_isSplitAt G j hr (Fin.last n)
  obtain ⟨Dz, hDz⟩ := exists_isSplitAt G j hr 0
  have hcyc : Joined Dl Dz := Joined.of_isCyclicPermutation (hDl.isCyclicPermutation hDz)
  rcases Nat.lt_or_ge (x : ℕ) p with hxp | hpx
  · by_cases hmid : (x : ℕ) < o ∧ (o : ℕ) < p
    · -- the `O` stands between the `X` and the new column: walk right, around the diagram
      have h1 : Joined G' Dl := IsSplitAt.joined_of_add hr (n - p) hG' hDl
        (by rw [Fin.val_last]; omega) fun k h1 _ => hav k (by omega) (by omega)
      have h3 : Joined Dz Db := IsSplitAt.joined_of_add hr x hDz hDb
        (by rw [Fin.val_castSucc, Fin.val_zero, zero_add]) fun k _ h2 => by
          rw [Fin.val_castSucc] at h2
          exact hav k (by omega) (by omega)
      exact ⟨Db, hXb, (h1.trans (hcyc.trans h3)).2⟩
    · -- walk left to the position just after the `X`
      have h1 : Joined Da G' := IsSplitAt.joined_of_add hr (p - (x + 1)) hDa hG'
        (by rw [Fin.val_succ]; omega) fun k h1 h2 => by
          rw [Fin.val_succ] at h1
          exact hav k (by omega) (by omega)
      exact ⟨Da, hXa, h1.1⟩
  · by_cases hmid : (p : ℕ) ≤ o ∧ (o : ℕ) < x
    · -- the `O` stands between the new column and the `X`: walk left, around the diagram
      have h1 : Joined Dz G' := IsSplitAt.joined_of_add hr p hDz hG'
        (by rw [Fin.val_zero, zero_add]) fun k _ h2 => hav k (by omega) (by omega)
      have h3 : Joined Da Dl := IsSplitAt.joined_of_add hr (n - (x + 1)) hDa hDl
        (by rw [Fin.val_succ, Fin.val_last]; omega) fun k h1 _ => by
          rw [Fin.val_succ] at h1
          exact hav k (by omega) (by omega)
      exact ⟨Da, hXa, (h3.trans (hcyc.trans h1)).1⟩
    · -- walk right to the position just before the `X`
      have h1 : Joined G' Db := IsSplitAt.joined_of_add hr (x - p) hG' hDb
        (by rw [Fin.val_castSucc]; omega) fun k h1 h2 => by
          rw [Fin.val_castSucc] at h2
          exact hav k (by omega) (by omega)
      exact ⟨Db, hXb, h1.2⟩

end Diagram

end Grid
