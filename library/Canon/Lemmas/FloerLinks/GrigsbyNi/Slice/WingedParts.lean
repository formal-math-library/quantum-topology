/-
The parts of a winged grid and their ends in the wings.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedGrid
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Parts of winged grids

A set of marked cells of a winged grid other than the corner is a part if with a cell it contains
all marked cells of its row, unless this is the last, and of its column, unless this is the first
(`Grid.IsWingPart`): a union of components.  Its ends are its degrees in the first column and in
the last row (`Grid.colEnds`, `Grid.rowEnds`).  A part passes through exchanges of inner columns
and through destabilisations; the numbers of its ends in the two wings drop by the same amount
(`Grid.IsWingPart.exists_ends_pushCells`).  A grid is separated if every end lies in a part with
at most one end in each wing (`Grid.IsSeparated`), and stays so.

## Main declarations

* `Grid.IsWingPart`, `Grid.colEnds`, `Grid.rowEnds`, `Grid.IsSeparated`.
* `Grid.IsWingPart.exists_ends_pushCells`, `Grid.IsWingPart.pullCells`,
  `Grid.IsSeparated.deleteRowDegree`.
-/

open Finset

namespace Grid

/-- A set of marked cells other than the corner, with all marked cells of their rows and columns
outside the wings. -/
structure IsWingPart {N : ℕ} (d : Fin (N + 1) × Fin (N + 1) → ℕ)
    (S : Set (Fin (N + 1) × Fin (N + 1))) : Prop where
  /-- The cells are marked. -/
  pos : ∀ v ∈ S, 0 < d v
  /-- The corner is left out. -/
  ne_corner : ∀ v ∈ S, v ≠ (0, Fin.last N)
  /-- With a cell outside the last row, the marked cells of its row. -/
  mem_row : ∀ v ∈ S, v.2 ≠ Fin.last N → ∀ x, 0 < d (x, v.2) → (x, v.2) ∈ S
  /-- With a cell outside the first column, the marked cells of its column. -/
  mem_col : ∀ v ∈ S, v.1 ≠ 0 → ∀ y, 0 < d (v.1, y) → (v.1, y) ∈ S

/-- The ends of a part in the first column. -/
noncomputable def colEnds {N : ℕ} (d : Fin (N + 1) × Fin (N + 1) → ℕ)
    (S : Set (Fin (N + 1) × Fin (N + 1))) : ℕ :=
  ∑ y, S.indicator d (0, y)

/-- The ends of a part in the last row. -/
noncomputable def rowEnds {N : ℕ} (d : Fin (N + 1) × Fin (N + 1) → ℕ)
    (S : Set (Fin (N + 1) × Fin (N + 1))) : ℕ :=
  ∑ x, S.indicator d (x, Fin.last N)

/-- Every marked cell of the wings other than the corner is in a part with at most one end in
each wing. -/
def IsSeparated {N : ℕ} (d : Fin (N + 1) × Fin (N + 1) → ℕ) : Prop :=
  ∀ v, 0 < d v → v ≠ (0, Fin.last N) → v.1 = 0 ∨ v.2 = Fin.last N →
    ∃ S, IsWingPart d S ∧ v ∈ S ∧ colEnds d S ≤ 1 ∧ rowEnds d S ≤ 1

/-- The cells that cells of `S` outside the deleted row become, the corner left out. -/
def pushCells {n : ℕ} (c : Fin (n + 1)) (r : Fin (n + 2))
    (S : Set (Fin (n + 2) × Fin (n + 2))) : Set (Fin (n + 1) × Fin (n + 1)) :=
  {q | q ≠ (0, Fin.last n) ∧ ∃ l, c.predAbove l = q.1 ∧ (l, r.succAbove q.2) ∈ S}

/-- The marked cells of the columns that become columns of `S`. -/
def pullCells {n : ℕ} (d : Fin (n + 2) × Fin (n + 2) → ℕ) (c : Fin (n + 1))
    (S : Set (Fin (n + 1) × Fin (n + 1))) : Set (Fin (n + 2) × Fin (n + 2)) :=
  {v | 0 < d v ∧ ∃ q ∈ S, q.1 = c.predAbove v.1}

/-- A marked cell outside the deleted row is marked after the deletion. -/
theorem deleteRowDegree_pos {n : ℕ} {d : Fin (n + 1) × Fin (n + 1) → ℕ} {c : Fin n}
    {r l : Fin (n + 1)} {y : Fin n} (h : 0 < d (l, r.succAbove y)) :
    0 < deleteRowDegree c r d (c.predAbove l, y) :=
  h.trans_le (single_le_sum (f := fun l => d (l, r.succAbove y)) (fun _ _ => Nat.zero_le _)
    (mem_filter.2 ⟨mem_univ l, rfl⟩))

/-- An end is at most the ends of its part. -/
theorem IsSeparated.le_one {N : ℕ} {d : Fin (N + 1) × Fin (N + 1) → ℕ} (h : IsSeparated d)
    {v : Fin (N + 1) × Fin (N + 1)} (hv : v ≠ (0, Fin.last N))
    (he : v.1 = 0 ∨ v.2 = Fin.last N) : d v ≤ 1 := by
  rcases Nat.eq_zero_or_pos (d v) with h0 | h0
  · omega
  obtain ⟨S, -, hvS, hc, hr⟩ := h v h0 hv he
  rw [← Set.indicator_of_mem hvS d]
  obtain ⟨x, y⟩ := v
  rcases he with rfl | rfl
  · exact (single_le_sum (f := fun y => S.indicator d (0, y)) (fun _ _ => Nat.zero_le _)
      (mem_univ y)).trans hc
  · exact (single_le_sum (f := fun x => S.indicator d (x, Fin.last N)) (fun _ _ => Nat.zero_le _)
      (mem_univ x)).trans hr

section Swap

variable {N : ℕ} {d : Fin (N + 1) × Fin (N + 1) → ℕ} {S : Set (Fin (N + 1) × Fin (N + 1))}
  {i j : Fin (N + 1)} (hi : i ≠ 0) (hj : j ≠ 0)

include hi hj in
/-- An exchange of inner columns keeps the first column. -/
theorem swap_eq_zero_iff (x : Fin (N + 1)) : Equiv.swap i j x = 0 ↔ x = 0 := by
  rw [← Equiv.apply_eq_iff_eq (Equiv.swap i j), Equiv.swap_apply_self,
    Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]

include hi hj in
/-- An exchange of inner columns keeps parts. -/
theorem IsWingPart.swapWeight (h : IsWingPart d S) :
    IsWingPart (Grid.swapWeight i j d) {p | (Equiv.swap i j p.1, p.2) ∈ S} := by
  refine ⟨fun v hv => h.pos _ hv, fun v hv e => h.ne_corner _ hv ?_, fun v hv hr x hx => ?_,
    fun v hv hc y hy => ?_⟩
  · rw [e, Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
  · exact h.mem_row _ hv hr (Equiv.swap i j x) hx
  · exact h.mem_col _ hv (fun e => hc ((swap_eq_zero_iff hi hj v.1).1 e)) y hy

include hi hj in
/-- An exchange of inner columns keeps the ends. -/
theorem ends_swapWeight :
    colEnds (Grid.swapWeight i j d) {p | (Equiv.swap i j p.1, p.2) ∈ S} = colEnds d S ∧
      rowEnds (Grid.swapWeight i j d) {p | (Equiv.swap i j p.1, p.2) ∈ S} = rowEnds d S := by
  have key : ∀ p, Set.indicator {p | (Equiv.swap i j p.1, p.2) ∈ S} (Grid.swapWeight i j d) p =
      S.indicator d (Equiv.swap i j p.1, p.2) := fun p => by
    classical
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Grid.swapWeight]
  refine ⟨?_, ?_⟩
  · simp only [colEnds, key, Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
  · simp only [rowEnds, key]
    exact Equiv.sum_comp (Equiv.swap i j) fun x => S.indicator d (x, Fin.last N)

include hi hj in
/-- An exchange of inner columns keeps a grid separated. -/
theorem IsSeparated.swapWeight (h : IsSeparated d) : IsSeparated (Grid.swapWeight i j d) := by
  intro v hv hne he
  obtain ⟨S, hS, hvS, hc, hr⟩ := h (Equiv.swap i j v.1, v.2) hv
    (fun e => hne (Prod.ext ((swap_eq_zero_iff hi hj v.1).1 (congrArg Prod.fst e))
      (congrArg Prod.snd e :)))
    (he.imp_left (swap_eq_zero_iff hi hj v.1).2)
  obtain ⟨h1, h2⟩ := ends_swapWeight (d := d) (S := S) hi hj
  exact ⟨_, hS.swapWeight hi hj, hvS, h1 ▸ hc, h2 ▸ hr⟩

end Swap

section Delete

variable {n : ℕ} {d : Fin (n + 2) × Fin (n + 2) → ℕ} {c : Fin (n + 1)} {r : Fin (n + 2)}
  {S : Set (Fin (n + 2) × Fin (n + 2))} (h : IsWinged d) (hrl : r ≠ Fin.last (n + 1))
  (hr : d (c.castSucc, r) + d (c.succ, r) = 2)

omit h hrl hr in
/-- A column that becomes another than the first is not the first. -/
theorem ne_zero_of_predAbove_ne_zero {l : Fin (n + 2)} (hl : c.predAbove l ≠ 0) : l ≠ 0 := by
  rintro rfl
  exact hl (Fin.predAbove_right_zero (i := c))

include h hrl hr in
/-- Marked cells outside the deleted row that become cells of one inner column are in the same
parts. -/
theorem IsWingPart.mem_of_fibre (hS : IsWingPart d S) {l l' : Fin (n + 2)} {y y' : Fin (n + 1)}
    (hl : (l, r.succAbove y) ∈ S) (hll : c.predAbove l = c.predAbove l')
    (h0 : c.predAbove l ≠ 0) (hd : 0 < d (l', r.succAbove y')) : (l', r.succAbove y') ∈ S := by
  have hl0 : l ≠ 0 := ne_zero_of_predAbove_ne_zero h0
  have hl0' : l' ≠ 0 := ne_zero_of_predAbove_ne_zero (hll ▸ h0)
  by_cases he : l = l'
  · exact he ▸ hS.mem_col _ hl hl0 _ (he ▸ hd)
  have hc : c.predAbove l = c := by
    by_contra hne
    exact he (eq_of_predAbove_eq_of_ne hll hne)
  have hone : ∀ l y, l ≠ 0 → 0 < d (l, r.succAbove y) → d (l, r) ≤ 1 := fun l y hl0 hd => by
    have h1 : d (l, r.succAbove y) + d (l, r) ≤ ∑ z, d (l, z) :=
      Finset.add_le_sum (f := fun z => d (l, z)) (fun z _ => Nat.zero_le _)
        (mem_univ _) (mem_univ r) (Fin.succAbove_ne r y)
    rw [h.col_sum l hl0] at h1
    omega
  have h1 := hone l y hl0 (hS.pos _ hl)
  have h2 := hone l' y' hl0' hd
  have hboth : 0 < d (l, r) ∧ 0 < d (l', r) := by
    rcases (predAbove_eq_self_iff c l).1 hc with rfl | rfl <;>
      rcases (predAbove_eq_self_iff c l').1 (hll ▸ hc) with rfl | rfl <;>
      first
        | exact absurd rfl he
        | omega
  exact hS.mem_col _ (hS.mem_row _ (hS.mem_col _ hl hl0 r hboth.1) hrl l' hboth.2) hl0' _ hd

include h hrl hr in
/-- The image of a part is a part. -/
theorem IsWingPart.pushCells (hS : IsWingPart d S) :
    IsWingPart (Grid.deleteRowDegree c r d) (Grid.pushCells c r S) := by
  refine ⟨fun q hq => ?_, fun q hq => hq.1, fun q hq hy x hx => ?_, fun q hq hx y hy => ?_⟩ <;>
    obtain ⟨x₀, y₀⟩ := q <;> obtain ⟨-, l, hlq, hl⟩ := hq <;> simp only at hlq hl ⊢
  · subst hlq
    exact deleteRowDegree_pos (hS.pos _ hl)
  · obtain ⟨l', hl', hne⟩ := exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hx)
    exact ⟨fun e => hy (congrArg Prod.snd e), l', (mem_filter.1 hl').2,
      hS.mem_row _ hl (fun e => hy ((succAbove_eq_last_iff hrl _).1 e)) l'
        (Nat.pos_of_ne_zero hne)⟩
  · obtain ⟨l', hl', hne⟩ := exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hy)
    exact ⟨fun e => hx (congrArg Prod.fst e), l', (mem_filter.1 hl').2,
      hS.mem_of_fibre h hrl hr hl (hlq.trans (mem_filter.1 hl').2.symm) (hlq.symm ▸ hx)
        (Nat.pos_of_ne_zero hne)⟩

include h hrl hr in
/-- The degrees of the image away from the corner are those of the part, fibre by fibre. -/
theorem IsWingPart.indicator_pushCells (hS : IsWingPart d S) {q : Fin (n + 1) × Fin (n + 1)}
    (hq : q ≠ (0, Fin.last n)) :
    (Grid.pushCells c r S).indicator (Grid.deleteRowDegree c r d) q =
      ∑ l ∈ univ.filter (fun l => c.predAbove l = q.1),
        S.indicator d (l, r.succAbove q.2) := by
  classical
  obtain ⟨x, y⟩ := q
  simp only [Set.indicator_apply]
  split_ifs with hmem
  · obtain ⟨-, l₀, hl₀, hl₀S⟩ := hmem
    refine sum_congr rfl fun l hl => ?_
    obtain rfl : c.predAbove l = x := (mem_filter.1 hl).2
    rcases Nat.eq_zero_or_pos (d (l, r.succAbove y)) with h0 | h0
    · simp [h0]
    · rw [if_pos]
      by_cases hx : c.predAbove l = 0
      · refine hS.mem_row _ hl₀S (fun e => hq ?_) l h0
        exact Prod.ext hx ((succAbove_eq_last_iff hrl y).1 e)
      · exact hS.mem_of_fibre h hrl hr hl₀S hl₀ (hl₀.symm ▸ hx) h0
  · exact (sum_eq_zero fun l hl => if_neg fun hlS => hmem ⟨hq, l, (mem_filter.1 hl).2, hlS⟩).symm

include h hrl hr in
/-- **Destabilisation lowers the numbers of ends in the two wings alike**, unless it deletes a
double cell of the first column. -/
theorem IsWingPart.exists_ends_pushCells (hS : IsWingPart d S) (hd0 : d (0, r) ≠ 2) :
    ∃ δ, colEnds d S = colEnds (Grid.deleteRowDegree c r d) (Grid.pushCells c r S) + δ ∧
      rowEnds d S = rowEnds (Grid.deleteRowDegree c r d) (Grid.pushCells c r S) + δ := by
  classical
  set S' := Grid.pushCells c r S
  set d' := Grid.deleteRowDegree c r d
  let F := univ.filter fun l => c.predAbove l = 0
  have hlast : r.succAbove (Fin.last n) = Fin.last (n + 1) := (succAbove_eq_last_iff hrl _).2 rfl
  have hcorner : S'.indicator d' (0, Fin.last n) = 0 :=
    Set.indicator_of_notMem (fun hm => hm.1 rfl) _
  refine ⟨∑ l ∈ F, S.indicator d (l, Fin.last (n + 1)), ?_, ?_⟩
  · -- the first column takes in, from the second, as much as it loses in the deleted row
    have hmove : S.indicator d (0, r) = ∑ l ∈ F.erase 0, ∑ y, S.indicator d (l, r.succAbove y) := by
      by_cases hc : c = 0
      · subst hc
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hr
        have h10 : (1 : Fin (n + 2)) ≠ 0 := by simp
        have hF : F.erase 0 = {(1 : Fin (n + 2))} := by
          ext l
          simp only [F, mem_erase, mem_filter, mem_univ, true_and, mem_singleton,
            predAbove_eq_self_iff, Fin.castSucc_zero, Fin.succ_zero_eq_one]
          exact ⟨fun hl => hl.2.resolve_left hl.1, fun hl => ⟨hl ▸ h10, Or.inr hl⟩⟩
        rw [hF, sum_singleton]
        have hsum : ∑ y, d (1, r.succAbove y) = d (0, r) := by
          have h1 := Fin.sum_univ_succAbove (fun y => d (1, y)) r
          rw [h.col_sum 1 h10] at h1
          omega
        have h1r : 0 < d (1, r) := by omega
        by_cases hm : (1, r) ∈ S
        · have hcol : ∀ y, S.indicator d (1, r.succAbove y) = d (1, r.succAbove y) := fun y => by
            rcases Nat.eq_zero_or_pos (d (1, r.succAbove y)) with h0 | h0
            · simp [h0]
            · exact Set.indicator_of_mem (hS.mem_col _ hm h10 _ h0) _
          rw [sum_congr rfl fun y _ => hcol y, hsum]
          rcases Nat.eq_zero_or_pos (d (0, r)) with h0 | h0
          · simp [h0]
          · exact Set.indicator_of_mem (hS.mem_row _ hm hrl 0 h0) _
        · rw [Set.indicator_of_notMem fun hm' => hm (hS.mem_row _ hm' hrl 1 h1r), sum_eq_zero]
          exact fun y _ => Set.indicator_of_notMem (fun hm' => hm (hS.mem_col _ hm' h10 r h1r)) _
      · have hF : F.erase 0 = ∅ := by
          ext l
          simp only [F, mem_erase, mem_filter, mem_univ, true_and, notMem_empty, iff_false,
            not_and]
          intro hl he
          exact hl (eq_of_predAbove_eq_of_ne (he.trans (Fin.predAbove_right_zero (i := c)).symm)
            (he ▸ Ne.symm hc))
        rw [hF, sum_empty]
        have h0 : d (0, r) = 0 := h.eq_zero_of_row hrl (ne_of_lt Fin.castSucc_lt_succ) hr
          (fun e => hc (Fin.castSucc_eq_zero_iff.1 e.symm)) (Fin.succ_ne_zero c).symm
        exact Set.indicator_apply_eq_zero.2 fun _ => h0
    have hF0 : (0 : Fin (n + 2)) ∈ F := by simp [F]
    have hcol' : colEnds d' S' + ∑ l ∈ F, S.indicator d (l, Fin.last (n + 1)) =
        ∑ y, ∑ l ∈ F, S.indicator d (l, r.succAbove y) := by
      rw [colEnds, ← add_sum_erase univ (fun y => S'.indicator d' (0, y)) (mem_univ (Fin.last n)),
        hcorner, zero_add, ← add_sum_erase univ (fun y => ∑ l ∈ F, S.indicator d (l, r.succAbove y))
          (mem_univ (Fin.last n)), hlast, add_comm]
      congr 1
      exact sum_congr rfl fun y hy => hS.indicator_pushCells h hrl hr fun e =>
        (mem_erase.1 hy).1 (congrArg Prod.snd e)
    rw [hcol', colEnds, Fin.sum_univ_succAbove (fun y => S.indicator d (0, y)) r, hmove,
      sum_comm (s := univ) (t := F), ← add_sum_erase F _ hF0, add_comm]
  · rw [rowEnds, rowEnds, ← sum_fiberwise univ c.predAbove fun l => S.indicator d (l, Fin.last _),
      ← add_sum_erase univ _ (mem_univ (0 : Fin (n + 1))),
      ← add_sum_erase univ (fun x => S'.indicator d' (x, Fin.last n))
        (mem_univ (0 : Fin (n + 1))), hcorner, zero_add, add_comm]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [hS.indicator_pushCells h hrl hr fun e => (mem_erase.1 hx).1 (congrArg Prod.fst e)]
    simp only [hlast]

include h hrl hr in
/-- **Destabilisation keeps a grid separated.** -/
theorem IsSeparated.deleteRowDegree (hsep : IsSeparated d) :
    IsSeparated (Grid.deleteRowDegree c r d) := by
  intro q hq hne he
  obtain ⟨x, y⟩ := q
  obtain ⟨l, hl, hd⟩ := exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 hq)
  obtain rfl : c.predAbove l = x := (mem_filter.1 hl).2
  have hd' : 0 < d (l, r.succAbove y) := Nat.pos_of_ne_zero hd
  have hd0 : d (0, r) ≠ 2 := fun e => by
    have := hsep.le_one (v := (0, r)) (fun e' => hrl (congrArg Prod.snd e')) (Or.inl rfl)
    omega
  suffices hv : ∃ S, IsWingPart d S ∧ (l, r.succAbove y) ∈ S ∧
      colEnds d S ≤ 1 ∧ rowEnds d S ≤ 1 by
    obtain ⟨S, hS, hlS, hc, hrE⟩ := hv
    obtain ⟨δ, h1, h2⟩ := hS.exists_ends_pushCells h hrl hr hd0
    exact ⟨_, hS.pushCells h hrl hr, ⟨hne, l, rfl, hlS⟩, by omega, by omega⟩
  have hcv : (l, r.succAbove y) ≠ (0, Fin.last (n + 1)) := fun e => hne (by
    simp only [Prod.mk.injEq, succAbove_eq_last_iff hrl] at e
    rw [e.1, e.2, Fin.predAbove_right_zero])
  by_cases hwing : l = 0 ∨ r.succAbove y = Fin.last (n + 1)
  · exact hsep _ hd' hcv hwing
  rw [not_or] at hwing
  -- the second column, merged into the first, meets it in the deleted row
  have hx : c.predAbove l = 0 :=
    he.resolve_right fun e => hwing.2 ((succAbove_eq_last_iff hrl y).2 e)
  have hc : c = 0 := by
    by_contra hne'
    exact hwing.1 (eq_of_predAbove_eq_of_ne (hx.trans (Fin.predAbove_right_zero (i := c)).symm)
      (hx ▸ Ne.symm hne'))
  subst hc
  obtain rfl : l = 1 :=
    (((predAbove_eq_self_iff 0 l).1 hx).resolve_left hwing.1).trans Fin.succ_zero_eq_one
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hr
  have h1 : d (1, r) ≤ 1 := by
    have h1 : d (1, r.succAbove y) + d (1, r) ≤ ∑ z, d (1, z) :=
      Finset.add_le_sum (f := fun z => d (1, z)) (fun z _ => Nat.zero_le _)
        (mem_univ _) (mem_univ r) (Fin.succAbove_ne r y)
    rw [h.col_sum 1 hwing.1] at h1
    omega
  obtain ⟨S, hS, hS0, hcE, hrE⟩ := hsep (0, r) (by omega)
    (fun e => hrl (congrArg Prod.snd e)) (Or.inl rfl)
  exact ⟨S, hS, hS.mem_col _ (hS.mem_row _ hS0 hrl 1 (show 0 < d (1, r) by omega)) hwing.1 _ hd',
    hcE, hrE⟩

include h hrl hr in
/-- **A part without ends** comes from one. -/
theorem IsWingPart.pullCells {S : Set (Fin (n + 1) × Fin (n + 1))}
    (hS : IsWingPart (Grid.deleteRowDegree c r d) S)
    (hin : ∀ q ∈ S, q.1 ≠ 0 ∧ q.2 ≠ Fin.last n) :
    IsWingPart d (Grid.pullCells d c S) ∧
      ∀ v ∈ Grid.pullCells d c S, v.1 ≠ 0 ∧ v.2 ≠ Fin.last (n + 1) := by
  have hinner : ∀ v ∈ Grid.pullCells d c S, v.1 ≠ 0 ∧ v.2 ≠ Fin.last (n + 1) := by
    rintro ⟨x, z⟩ ⟨hd, q, hq, hqx⟩
    refine ⟨ne_zero_of_predAbove_ne_zero (hqx ▸ (hin q hq).1), fun hz => ?_⟩
    subst hz
    refine (hin (q.1, Fin.last n) (hS.mem_col q hq (hin q hq).1 _ ?_)).2 rfl
    rw [hqx]
    exact deleteRowDegree_pos (by rwa [(succAbove_eq_last_iff hrl _).2 rfl])
  refine ⟨⟨fun v hv => hv.1, fun v hv e => (hinner v hv).1 (by rw [e]), fun v hv hlast x hx => ?_,
    fun v hv _ y hy => ⟨hy, hv.2⟩⟩, hinner⟩
  obtain ⟨u, z⟩ := v
  obtain ⟨hd, q, hq, hqu⟩ := hv
  refine ⟨hx, ?_⟩
  simp only at hd hqu hlast hx ⊢
  by_cases hz : z = r
  · subst hz
    have hc : ∀ l, 0 < d (l, z) → c.predAbove l = c := fun l hl => by
      by_contra hne
      rw [predAbove_eq_self_iff, not_or] at hne
      rw [h.eq_zero_of_row hrl (ne_of_lt Fin.castSucc_lt_succ) hr hne.1 hne.2] at hl
      exact lt_irrefl 0 hl
    exact ⟨q, hq, by rw [hqu, hc u hd, hc x hx]⟩
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hz
    refine ⟨(c.predAbove x, y), hS.mem_row (q.1, y)
      (hS.mem_col q hq (hin q hq).1 y ?_) (fun e => hlast ((succAbove_eq_last_iff hrl y).2 e))
      _ (deleteRowDegree_pos hx), rfl⟩
    rw [hqu]
    exact deleteRowDegree_pos hd

end Delete

end Grid
