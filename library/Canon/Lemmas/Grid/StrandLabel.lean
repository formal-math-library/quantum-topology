/-
The strands of the braid of a grid diagram, labelled by the components of the diagram.
-/
import Canon.Lemmas.Braid.StrandLayer
import Canon.Lemmas.Grid.JumpBurau

/-!
# Labels of the strands of the braid of a grid diagram

The strands of the braid of a planar grid diagram `G` are the rows met by the vertical line on
the left of the first column, numbered from the bottom.  A labelling `lab` of the columns of `G`
that is constant on the components of `G` labels every row, by the label of the columns of its
two decorations, and so every strand.  Across a column the strand in the row of the `X` jumps to
the row of the `O`, in a column of the same component, and every other strand keeps its row:
the permutation of the strands of the braid word of `G` preserves the labels of the strands
(`Grid.Diagram.strandLabel_strandPerm`).

## Main definitions

* `Grid.Diagram.strandRow G a`: the row of the strand in position `a`.
* `Grid.Diagram.strandLabel G lab a`: the label of the strand in position `a`.
-/

namespace Braid

variable {m : ℕ}

/-- The permutation of the strands when the strand in position `p` jumps upwards over `k`
strands, through the letters `σ_p⁻¹, …, σ_(p+k-1)⁻¹`: it arrives in position `p + k`, the
strands in the positions `p + 1, …, p + k` move down by one, and the others stay. -/
theorem strandPerm_up_val {p k : ℕ} (hk : p + k < m) (a : Fin m) :
    ((strandPerm (((List.range k).map fun b => (p + b, false)).filterMap
        (Burau.letterOfNat m)) a : Fin m) : ℕ) =
      if (a : ℕ) = p then p + k else if p < (a : ℕ) ∧ (a : ℕ) ≤ p + k then (a : ℕ) - 1
      else (a : ℕ) := by
  induction k generalizing p a with
  | zero =>
    rw [List.range_zero, List.map_nil, List.filterMap_nil, strandPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    have hp : p < m - 1 := by omega
    have hl : Burau.letterOfNat m (p + 0, false) = some (⟨p, hp⟩, false) := by
      simp [Burau.letterOfNat, hp]
    have hrest : (List.map Nat.succ (List.range k)).map (fun b => (p + b, false)) =
        (List.range k).map fun b => (p + 1 + b, false) := by
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Prod.mk.injEq, and_true]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.filterMap_cons_some hl, hrest,
      strandPerm_cons, Equiv.Perm.mul_apply, ih (p := p + 1) (by omega), adjSwap_val]
    simp only
    split_ifs <;> omega

/-- The permutation of the strands when the strand in position `p` jumps downwards over `k`
strands, through the letters `σ_(p-1), …, σ_(p-k)`: it arrives in position `p - k`, the strands
in the positions `p - k, …, p - 1` move up by one, and the others stay. -/
theorem strandPerm_down_val {p k : ℕ} (hk : k ≤ p) (hp : p < m) (a : Fin m) :
    ((strandPerm (((List.range k).map fun b => (p - 1 - b, true)).filterMap
        (Burau.letterOfNat m)) a : Fin m) : ℕ) =
      if (a : ℕ) = p then p - k else if p - k ≤ (a : ℕ) ∧ (a : ℕ) < p then (a : ℕ) + 1
      else (a : ℕ) := by
  induction k generalizing p a with
  | zero =>
    rw [List.range_zero, List.map_nil, List.filterMap_nil, strandPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    have hp' : p - 1 < m - 1 := by omega
    have hl : Burau.letterOfNat m (p - 1 - 0, true) = some (⟨p - 1, hp'⟩, true) := by
      simp [Burau.letterOfNat, hp']
    have hrest : (List.map Nat.succ (List.range k)).map (fun b => (p - 1 - b, true)) =
        (List.range k).map fun b => (p - 1 - 1 - b, true) := by
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Prod.mk.injEq, and_true]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.filterMap_cons_some hl, hrest,
      strandPerm_cons, Equiv.Perm.mul_apply, ih (p := p - 1) (by omega) (by omega), adjSwap_val]
    simp only
    split_ifs <;> omega

end Braid

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n)

/-- **Across a column the strands follow their rows.**  The crossings made in the column `i`
carry the strand in the row of the `X` of the column to the row of its `O`, and the strand of
every other row met before the column to the same row: the position of a strand after the
column is the position of its row among the rows met after the column. -/
theorem strandPerm_columnWord_val (i : Fin n) {r : Fin n} (hr : r ∈ G.rowsBefore i) :
    ((Braid.strandPerm (G.columnWord i)
        ⟨G.rankBefore i r, G.rankBefore_lt i.isLt.le hr⟩ : Fin G.braidStrands) : ℕ) =
      G.rankBefore (i + 1) (if r = G.X i then G.O i else r) := by
  have hi : (i : ℕ) ≤ n := i.isLt.le
  have hmX := G.X_mem_rowsBefore i
  have hO : r ≠ G.O i := fun h => G.O_notMem_rowsBefore i (h ▸ hr)
  have hrank := G.rankBefore_succ_add i r
  have hrankO := G.rankBefore_succ_O i
  unfold columnWord columnLetters
  split_ifs with h hX hX
  · -- the strand of the `X` jumps upwards
    have hK := card_filter_lt_eq_of_lt hmX h
    have hle := G.rankBefore_le hi (G.O i)
    have hk : ((G.rowsBefore i).filter fun j => j < G.X i).card +
        ((G.rowsBefore i).filter fun j => G.X i < j ∧ j < G.O i).card < G.braidStrands := by
      unfold rankBefore at hle
      omega
    rw [Braid.strandPerm_up_val hk, if_pos h] at *
    subst hX
    simp only
    unfold rankBefore at hrankO ⊢
    rw [if_pos rfl]
    omega
  · -- another strand, while the strand of the `X` jumps upwards
    have hK := card_filter_lt_eq_of_lt hmX h
    have hle := G.rankBefore_le hi (G.O i)
    have hk : ((G.rowsBefore i).filter fun j => j < G.X i).card +
        ((G.rowsBefore i).filter fun j => G.X i < j ∧ j < G.O i).card < G.braidStrands := by
      unfold rankBefore at hle
      omega
    rw [Braid.strandPerm_up_val hk]
    simp only
    rcases lt_or_gt_of_ne hX with h1 | h1
    · have h2 := G.rankBefore_lt_rankBefore hr h1
      have h3 : ¬ G.O i < r := not_lt.2 (h1.trans h).le
      rw [if_neg (not_lt.2 h1.le), if_neg h3] at hrank
      unfold rankBefore at h2 hrank ⊢
      split_ifs <;> omega
    · rcases lt_or_gt_of_ne hO with h4 | h4
      · have h2 := G.rankBefore_lt_rankBefore hmX h1
        have h3 := G.rankBefore_lt_rankBefore hr h4
        rw [if_pos h1, if_neg (not_lt.2 h4.le)] at hrank
        unfold rankBefore at h2 h3 hrank ⊢
        split_ifs <;> omega
      · have h2 := G.rankBefore_mono i h4.le
        have h2' := G.rankBefore_lt_rankBefore hmX h1
        rw [if_pos h1, if_pos h4] at hrank
        unfold rankBefore at h2 h2' hrank ⊢
        split_ifs <;> omega
  · -- the strand of the `X` jumps downwards
    have hox : G.O i < G.X i := lt_of_le_of_ne (not_lt.1 h) (G.O_ne_X i)
    have hK := card_filter_lt_eq_of_gt (G.O_notMem_rowsBefore i) hox
    have hp := G.rankBefore_lt hi hmX
    unfold rankBefore at hp
    rw [Braid.strandPerm_down_val (by omega) hp, if_neg h] at *
    subst hX
    simp only
    unfold rankBefore at hrankO ⊢
    rw [if_pos rfl]
    omega
  · -- another strand, while the strand of the `X` jumps downwards
    have hox : G.O i < G.X i := lt_of_le_of_ne (not_lt.1 h) (G.O_ne_X i)
    have hK := card_filter_lt_eq_of_gt (G.O_notMem_rowsBefore i) hox
    have hp := G.rankBefore_lt hi hmX
    unfold rankBefore at hp
    rw [Braid.strandPerm_down_val (by omega) hp]
    simp only
    rcases lt_or_gt_of_ne hX with h1 | h1
    · rcases lt_or_gt_of_ne hO with h4 | h4
      · have h2 := G.rankBefore_lt_rankBefore hr h4
        have h2' := G.rankBefore_lt_rankBefore hr h1
        rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h4.le)] at hrank
        unfold rankBefore at h2 h2' hrank ⊢
        split_ifs <;> omega
      · have h2 := G.rankBefore_mono i h4.le
        have h3 := G.rankBefore_lt_rankBefore hr h1
        rw [if_neg (not_lt.2 h1.le), if_pos h4] at hrank
        unfold rankBefore at h2 h3 hrank ⊢
        split_ifs <;> omega
    · have h2 := G.rankBefore_lt_rankBefore hmX h1
      rw [if_pos h1, if_pos (hox.trans h1)] at hrank
      unfold rankBefore at h2 hrank ⊢
      split_ifs <;> omega

/-- The position of a row among the rows met after the last column is its position among the
rows met before the first column. -/
theorem rankBefore_grid (j : Fin n) : G.rankBefore n j = G.rankBefore 0 j := by
  unfold rankBefore
  rw [G.rowsBefore_grid]

/-- **The strands follow their rows across the first `k` columns.**  The strand that starts in
a row `r` met before the first column is, after `k` columns, in a row `r'` met after them, and
every labelling of the rows that gives the same label to the rows of the `X` and of the `O` of
every column gives the same label to `r` and `r'`. -/
theorem exists_strandPerm_prefixWord_val {κ : Type*} (rowlab : Fin n → κ)
    (hlab : ∀ i, rowlab (G.X i) = rowlab (G.O i)) {k : ℕ} (hk : k ≤ n) {r : Fin n}
    (hr : r ∈ G.rowsBefore 0) :
    ∃ r' ∈ G.rowsBefore k,
      ((Braid.strandPerm (G.prefixWord k)
          ⟨G.rankBefore 0 r, G.rankBefore_lt (Nat.zero_le n) hr⟩ : Fin G.braidStrands) : ℕ) =
        G.rankBefore k r' ∧ rowlab r' = rowlab r := by
  induction k with
  | zero => exact ⟨r, hr, rfl, rfl⟩
  | succ k ih =>
    have hk' : k < n := hk
    obtain ⟨r₁, hr₁, hval, hl⟩ := ih hk'.le
    have hstep := G.strandPerm_columnWord_val ⟨k, hk'⟩ hr₁
    simp only at hstep
    have hfin : Braid.strandPerm (G.prefixWord k)
        ⟨G.rankBefore 0 r, G.rankBefore_lt (Nat.zero_le n) hr⟩ =
        ⟨G.rankBefore k r₁, G.rankBefore_lt hk'.le hr₁⟩ := Fin.ext hval
    refine ⟨if r₁ = G.X ⟨k, hk'⟩ then G.O ⟨k, hk'⟩ else r₁, ?_, ?_, ?_⟩
    · split_ifs with hX
      · exact G.O_mem_rowsBefore_succ ⟨k, hk'⟩
      · have hO : r₁ ≠ G.O ⟨k, hk'⟩ := fun h => G.O_notMem_rowsBefore ⟨k, hk'⟩ (h ▸ hr₁)
        exact (G.mem_rowsBefore_succ_iff ⟨k, hk'⟩ hX hO).2 hr₁
    · rw [G.prefixWord_succ hk', Braid.strandPerm_append, Equiv.Perm.mul_apply, hfin, hstep]
    · split_ifs with hX
      · rw [← hl, hX, hlab]
      · exact hl

/-- **The strands follow their rows once around.**  The strand that starts in a row `r` met
before the first column comes back, after all the columns, in a row `r'` met before the first
column, and every labelling of the rows that gives the same label to the rows of the `X` and of
the `O` of every column gives the same label to `r` and `r'`. -/
theorem exists_strandPerm_braidWord_val {κ : Type*} (rowlab : Fin n → κ)
    (hlab : ∀ i, rowlab (G.X i) = rowlab (G.O i)) {r : Fin n} (hr : r ∈ G.rowsBefore 0) :
    ∃ r' ∈ G.rowsBefore 0,
      ((Braid.strandPerm G.braidWord
          ⟨G.rankBefore 0 r, G.rankBefore_lt (Nat.zero_le n) hr⟩ : Fin G.braidStrands) : ℕ) =
        G.rankBefore 0 r' ∧ rowlab r' = rowlab r := by
  obtain ⟨r', hr', hval, hl⟩ := G.exists_strandPerm_prefixWord_val rowlab hlab le_rfl hr
  rw [G.rowsBefore_grid] at hr'
  rw [G.prefixWord_grid, G.rankBefore_grid] at hval
  exact ⟨r', hr', hval, hl⟩

/-- The row of the strand in position `a`, counted from the bottom, among the strands of the
braid of a grid diagram: the row met before the first column that has `a` such rows below it. -/
def strandRow (a : Fin G.braidStrands) : Fin n :=
  Finset.choose (fun j => G.rankBefore 0 j = (a : ℕ)) (G.rowsBefore 0)
    (G.existsUnique_rankBefore_eq (Nat.zero_le n) a.isLt)

/-- The row of a strand is met before the first column. -/
theorem strandRow_mem (a : Fin G.braidStrands) : G.strandRow a ∈ G.rowsBefore 0 :=
  Finset.choose_mem _ _ _

/-- The position of the row of the strand in position `a` is `a`. -/
theorem rankBefore_strandRow (a : Fin G.braidStrands) : G.rankBefore 0 (G.strandRow a) = a :=
  Finset.choose_property (fun j => G.rankBefore 0 j = (a : ℕ)) _ _

/-- The row of the strand in the position of a row met before the first column is that row. -/
theorem strandRow_rankBefore {r : Fin n} (hr : r ∈ G.rowsBefore 0) :
    G.strandRow ⟨G.rankBefore 0 r, G.rankBefore_lt (Nat.zero_le n) hr⟩ = r :=
  G.eq_of_rankBefore_eq (G.strandRow_mem _) hr (G.rankBefore_strandRow _)

/-- The label of the strand in position `a` of the braid of a grid diagram whose columns are
labelled by `lab`: the label of the column of the `O` of the row of the strand. -/
def strandLabel {κ : Type*} (lab : Fin n → κ) (a : Fin G.braidStrands) : κ :=
  lab (G.O.symm (G.strandRow a))

/-- The label of the strand in the position of a row met before the first column is the label
of the column of the `O` of that row. -/
theorem strandLabel_rankBefore {κ : Type*} (lab : Fin n → κ) {r : Fin n}
    (hr : r ∈ G.rowsBefore 0) :
    G.strandLabel lab ⟨G.rankBefore 0 r, G.rankBefore_lt (Nat.zero_le n) hr⟩ =
      lab (G.O.symm r) := by
  rw [strandLabel, G.strandRow_rankBefore hr]

/-- For a labelling of the columns that is constant on the components, the columns of the `O`
and of the `X` of a row have the same label. -/
theorem lab_symm_X_eq {κ : Type*} {lab : Fin n → κ} (hlab : ∀ c, lab (G.next c) = lab c)
    (r : Fin n) : lab (G.X.symm r) = lab (G.O.symm r) := by
  have h := hlab (G.O.symm r)
  rwa [next, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h

/-- **The braid of a grid diagram preserves the labels of its strands.**  If the labelling of
the columns is constant on the components of the diagram, then the strand that starts in the
position `a` ends in a position with the same label. -/
theorem strandLabel_strandPerm {κ : Type*} {lab : Fin n → κ}
    (hlab : ∀ c, lab (G.next c) = lab c) (a : Fin G.braidStrands) :
    G.strandLabel lab (Braid.strandPerm G.braidWord a) = G.strandLabel lab a := by
  have hrow : ∀ i, lab (G.O.symm (G.X i)) = lab (G.O.symm (G.O i)) := fun i => by
    rw [← G.lab_symm_X_eq hlab, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨r', hr', hval, hl⟩ :=
    G.exists_strandPerm_braidWord_val (fun r => lab (G.O.symm r)) hrow (G.strandRow_mem a)
  have ha : (⟨G.rankBefore 0 (G.strandRow a),
      G.rankBefore_lt (Nat.zero_le n) (G.strandRow_mem a)⟩ : Fin G.braidStrands) = a :=
    Fin.ext (G.rankBefore_strandRow a)
  rw [ha] at hval
  have hb : Braid.strandPerm G.braidWord a =
      ⟨G.rankBefore 0 r', G.rankBefore_lt (Nat.zero_le n) hr'⟩ := Fin.ext hval
  rw [hb, G.strandLabel_rankBefore lab hr']
  exact hl

/-- A labelling of the columns that is constant on the components is constant along the powers
of the permutation that runs along the components. -/
theorem lab_next_pow {κ : Type*} {lab : Fin n → κ} (hlab : ∀ c, lab (G.next c) = lab c)
    (q : ℕ) (c : Fin n) : lab ((G.next ^ q) c) = lab c := by
  induction q with
  | zero => rfl
  | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, hlab, ih]

/-- **The base slots carry the labels of their components.**  Let the components of a closed
braid of the braid word of a grid diagram start in the slots `f c`, one for every cycle of the
permutation of the strands, and let every row `j` met before the first column lie, with its
slot, on the component `c` for which the column of the `O` of `j` has the label `c`.  Then the
slot `f c` has the label `c`. -/
theorem strandLabel_base {ι : Type*} {lab : Fin n → ι} {f : ι → Fin G.braidStrands}
    (hbase : ∀ k : Fin G.braidStrands,
      ∃! c : ι, (Braid.strandPerm G.braidWord).SameCycle (f c) k)
    (hrow : ∀ (j : Fin n) (hj : j ∈ G.rowsBefore 0), ∃ c : ι, lab (G.O.symm j) = c ∧
      (Braid.strandPerm G.braidWord).SameCycle (f c)
        ⟨G.rankBefore 0 j, G.rankBefore_lt (Nat.zero_le n) hj⟩) (c : ι) :
    G.strandLabel lab (f c) = c := by
  obtain ⟨c', hc', hcyc⟩ := hrow (G.strandRow (f c)) (G.strandRow_mem (f c))
  have ha : (⟨G.rankBefore 0 (G.strandRow (f c)),
      G.rankBefore_lt (Nat.zero_le n) (G.strandRow_mem (f c))⟩ : Fin G.braidStrands) = f c :=
    Fin.ext (G.rankBefore_strandRow (f c))
  rw [ha] at hcyc
  have hcc : c' = c := (hbase (f c)).unique hcyc (Equiv.Perm.SameCycle.refl _ _)
  rw [strandLabel, hc', hcc]

end Diagram

end Grid
