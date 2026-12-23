/-
The Maslov function of a state of a grid diagram and of the state of its stabilization.
-/
import Canon.Lemmas.Grid.AlexanderIntegral
import Canon.Lemmas.Grid.StabilizationDefs

/-!
# Stabilization: the Maslov function of the states

The Maslov function of a grid diagram is a signed count of pairs of points, one above and to the
right of the other, among the points of a state and the decorations `O`.  This file writes that
count as `Grid.maslovSum` for an arbitrary placement of one decoration in every column, and shows
how it changes when a vertical and a horizontal circle are inserted, together with their
intersection point and a new column holding a decoration in one of the four squares around that
point: the count drops by one when the new decoration stands above and to the right, or below and
to the left, of the new point, and does not change otherwise.

## Main definitions and results

* `Grid.maslovSum`: the count `I(x, x) - I(x, f) - I(f, x) + I(f, f)`.
* `Grid.Diagram.maslov_eq_maslovSum`: the Maslov function is the count for the `O`s, plus one.
* `Grid.maslovSum_insertPoint`: the count after the insertion of a point and of a decoration
  next to it.
* `Grid.Diagram.StabX.maslov_insertPoint_of_blockOne`,
  `Grid.Diagram.StabX.maslov_insertPoint_of_blockTwo`: for a stabilization next to an `X`, the
  Maslov function of a state with the new lattice point inserted is that of the state minus one
  in the first pattern of the block, and that of the state in the second pattern.
-/

namespace Grid

open Equiv Finset

variable {n : ℕ}

/-- The Maslov function without its constant `1`, for an arbitrary placement `f` of one decoration
in every column (column `i`, row `f i`) and an arbitrary placement `x` of one point on every
vertical circle (circle `i`, horizontal circle `x i`): `I(x, x) - I(x, f) - I(f, x) + I(f, f)`
as a sum over the pairs of columns. -/
def maslovSum (f x : Fin n → Fin n) : ℤ :=
  ∑ i, ∑ j, ((if i < j ∧ x i < x j then 1 else 0) - (if i ≤ j ∧ x i ≤ f j then 1 else 0)
    - (if i < j ∧ f i < x j then 1 else 0) + (if i < j ∧ f i < f j then 1 else 0))

/-- The Maslov function of a grid diagram is `Grid.maslovSum` of its `O`s, plus one. -/
theorem Diagram.maslov_eq_maslovSum (G : Diagram n) (x : Perm (Fin n)) :
    G.maslov x = maslovSum G.O x + 1 := by
  unfold Diagram.maslov symPairCount maslovSum
  rw [pairCount_statePoints_statePoints, pairCount_statePoints_markPoints,
    pairCount_markPoints_statePoints, pairCount_markPoints_markPoints]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-! ### Numbers of circles, columns and rows after an insertion -/

section Numbers

/-- The number of `q.succAbove i`, from the numbers `θ` of `q` and `a` of `i`. -/
private def shiftAbove (θ a : ℕ) : ℕ := if a < θ then a else a + 1

/-- The number of the row `Grid.Diagram.splitRow j t r`, from the numbers of `j`, `t`, `r`. -/
private def splitVal (j t r : ℕ) : ℕ := if r = j then t else if r < j then r else r + 1

/-- The indicator of `a < b` and `u < v`. -/
private def indLt (a b u v : ℕ) : ℤ := if a < b ∧ u < v then 1 else 0

/-- The indicator of `a ≤ b` and `u ≤ v`. -/
private def indLe (a b u v : ℕ) : ℤ := if a ≤ b ∧ u ≤ v then 1 else 0

/-- The number of `q.succAbove i`. -/
private theorem val_succAbove_eq (q : Fin (n + 1)) (i : Fin n) :
    (q.succAbove i : ℕ) = shiftAbove q i := by
  unfold shiftAbove
  by_cases h : i.castSucc < q
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (by simpa [Fin.lt_def] using h),
      Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h), if_neg (by simpa [Fin.lt_def] using h),
      Fin.val_succ]

/-- The number of the row `Grid.Diagram.splitRow j t r`. -/
private theorem val_splitRow_eq (j : Fin n) (t : Fin (n + 1)) (r : Fin n) :
    (Diagram.splitRow j t r : ℕ) = splitVal j t r := by
  unfold Diagram.splitRow splitVal
  by_cases h : r = j
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]
    by_cases h' : r < j
    · rw [if_pos h', if_pos (Fin.lt_def.mp h'), Fin.val_castSucc]
    · rw [if_neg h', if_neg (fun h'' => h' (Fin.lt_def.mpr h'')), Fin.val_succ]

variable (c j p t t' : ℕ)

/-- Two old points of a state compare after the insertion as before. -/
private theorem indLt_state_state (a b u v : ℕ) :
    indLt (shiftAbove (c + 1) a) (shiftAbove (c + 1) b) (shiftAbove (j + 1) u)
      (shiftAbove (j + 1) v) = indLt a b u v := by
  unfold indLt shiftAbove
  split_ifs <;> omega

/-- An old point of a state and an old decoration compare after the insertion as before. -/
private theorem indLe_state_mark (hp : p = c ∨ p = c + 1) (ht : t' = j ∨ t' = j + 1)
    (a i u r : ℕ) :
    indLe (shiftAbove (c + 1) a) (shiftAbove p i) (shiftAbove (j + 1) u) (splitVal j t' r) =
      indLe a i u r := by
  unfold indLe shiftAbove splitVal
  split_ifs <;> omega

/-- An old decoration and an old point of a state compare after the insertion as before. -/
private theorem indLt_mark_state (hp : p = c ∨ p = c + 1) (ht : t' = j ∨ t' = j + 1)
    (i b r v : ℕ) :
    indLt (shiftAbove p i) (shiftAbove (c + 1) b) (splitVal j t' r) (shiftAbove (j + 1) v) =
      indLt i b r v := by
  unfold indLt shiftAbove splitVal
  split_ifs <;> omega

/-- Two old decorations compare after the insertion as before. -/
private theorem indLt_mark_mark (ht : t' = j ∨ t' = j + 1) (i k r s : ℕ) :
    indLt (shiftAbove p i) (shiftAbove p k) (splitVal j t' r) (splitVal j t' s) =
      indLt i k r s := by
  unfold indLt shiftAbove splitVal
  split_ifs <;> omega

/-- An old point of a state compares with the new point as with the new decoration. -/
private theorem indLt_state_new (hp : p = c ∨ p = c + 1)
    (ht : (t = j ∧ t' = j + 1) ∨ (t = j + 1 ∧ t' = j)) (a u : ℕ) :
    indLt (c + 1) (shiftAbove (c + 1) a) (j + 1) (shiftAbove (j + 1) u)
      + indLt (shiftAbove (c + 1) a) (c + 1) (shiftAbove (j + 1) u) (j + 1)
      - indLe (shiftAbove (c + 1) a) p (shiftAbove (j + 1) u) t
      - indLt p (shiftAbove (c + 1) a) t (shiftAbove (j + 1) u) = 0 := by
  unfold indLt indLe shiftAbove
  split_ifs <;> omega

/-- An old decoration compares with the new point as with the new decoration. -/
private theorem indLt_mark_new (hp : p = c ∨ p = c + 1)
    (ht : (t = j ∧ t' = j + 1) ∨ (t = j + 1 ∧ t' = j)) (i r : ℕ) :
    indLt p (shiftAbove p i) t (splitVal j t' r) + indLt (shiftAbove p i) p (splitVal j t' r) t
      - indLe (c + 1) (shiftAbove p i) (j + 1) (splitVal j t' r)
      - indLt (shiftAbove p i) (c + 1) (splitVal j t' r) (j + 1) = 0 := by
  unfold indLt indLe shiftAbove splitVal
  split_ifs <;> omega

/-- The new point and the new decoration are comparable exactly when the decoration stands above
and to the right, or below and to the left, of the point. -/
private theorem indLt_new_new (hp : p = c ∨ p = c + 1)
    (ht : (t = j ∧ t' = j + 1) ∨ (t = j + 1 ∧ t' = j)) :
    indLt (c + 1) (c + 1) (j + 1) (j + 1) - indLe (c + 1) p (j + 1) t - indLt p (c + 1) t (j + 1)
      + indLt p p t t = -(if (p = c + 1 ∧ t = j + 1) ∨ (p = c ∧ t = j) then 1 else 0) := by
  unfold indLt indLe
  split_ifs <;> omega

end Numbers

/-- A double sum over the circles of the enlarged grid, split at one circle in each variable. -/
private theorem sum_sum_succAbove (F : Fin (n + 1) → Fin (n + 1) → ℤ) (u v : Fin (n + 1)) :
    ∑ a, ∑ b, F a b = F u v + ∑ b : Fin n, F u (v.succAbove b)
      + ∑ a : Fin n, F (u.succAbove a) v
      + ∑ a : Fin n, ∑ b : Fin n, F (u.succAbove a) (v.succAbove b) := by
  rw [Fin.sum_univ_succAbove _ u, Fin.sum_univ_succAbove _ v]
  simp only [Fin.sum_univ_succAbove _ v, Finset.sum_add_distrib]
  ring

/-- `Grid.maslovSum` as a combination of four double sums of indicators. -/
private theorem maslovSum_eq (f x : Fin n → Fin n) :
    maslovSum f x = ∑ a : Fin n, ∑ b : Fin n, indLt a b (x a) (x b)
      - ∑ a : Fin n, ∑ i : Fin n, indLe a i (x a) (f i)
      - ∑ i : Fin n, ∑ b : Fin n, indLt i b (f i) (x b)
      + ∑ i : Fin n, ∑ k : Fin n, indLt i k (f i) (f k) := by
  unfold maslovSum indLt indLe
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fin.lt_def, Fin.le_def]

/-- **Inserting a point and a decoration next to it.**  Let a vertical circle be inserted after
the circle `c` and a horizontal circle after the circle `j`, so that the row `j` is split in two,
and let a new column `p` be inserted just before or just after the new vertical circle.  Let the
old decorations keep their columns and their rows, those of the row `j` going to the row `t'`, one
of the two halves of the row `j`, and let the new column hold a decoration in the other half `t`.
For the state obtained by adding the intersection point of the two new circles, `Grid.maslovSum`
is that of the old state, minus one when the new decoration stands above and to the right, or
below and to the left, of the new point. -/
theorem maslovSum_insertPoint (f : Fin n → Fin n) (f' : Fin (n + 1) → Fin (n + 1))
    (x : Perm (Fin n)) (c j : Fin n) (p t t' : Fin (n + 1))
    (hp : p = c.castSucc ∨ p = c.succ)
    (ht : (t = j.castSucc ∧ t' = j.succ) ∨ (t = j.succ ∧ t' = j.castSucc))
    (hf : ∀ i, f' (p.succAbove i) = Diagram.splitRow j t' (f i)) (hfp : f' p = t) :
    maslovSum f' (insertPoint c.succ j.succ x) =
      maslovSum f x - if (p = c.succ ∧ t = j.succ) ∨ (p = c.castSucc ∧ t = j.castSucc) then 1
        else 0 := by
  -- the numbers of the circles, columns and rows
  have hpv : (p : ℕ) = c ∨ (p : ℕ) = c + 1 := by
    rcases hp with h | h
    · exact Or.inl (by rw [h, Fin.val_castSucc])
    · exact Or.inr (by rw [h, Fin.val_succ])
  have htv : ((t : ℕ) = j ∧ (t' : ℕ) = j + 1) ∨ ((t : ℕ) = j + 1 ∧ (t' : ℕ) = j) := by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1, Fin.val_castSucc], by rw [h2, Fin.val_succ]⟩
    · exact Or.inr ⟨by rw [h1, Fin.val_succ], by rw [h2, Fin.val_castSucc]⟩
  have htv' : (t' : ℕ) = j ∨ (t' : ℕ) = j + 1 := by omega
  have hs : ∀ a : Fin n, ((c.succ.succAbove a : Fin (n + 1)) : ℕ) = shiftAbove (c + 1) a :=
    fun a => by rw [val_succAbove_eq, Fin.val_succ]
  have hg : ∀ i : Fin n, ((p.succAbove i : Fin (n + 1)) : ℕ) = shiftAbove p i :=
    fun i => val_succAbove_eq p i
  have hxs : ∀ a : Fin n, ((insertPoint c.succ j.succ x (c.succ.succAbove a) : Fin (n + 1)) : ℕ) =
      shiftAbove (j + 1) (x a) :=
    fun a => by rw [insertPoint_apply_succAbove, val_succAbove_eq, Fin.val_succ]
  have hxc : ((insertPoint c.succ j.succ x c.succ : Fin (n + 1)) : ℕ) = j + 1 := by
    rw [insertPoint_apply_self, Fin.val_succ]
  have hfv : ∀ i : Fin n, ((f' (p.succAbove i) : Fin (n + 1)) : ℕ) = splitVal j t' (f i) :=
    fun i => by rw [hf, val_splitRow_eq]
  have hcv : ((c.succ : Fin (n + 1)) : ℕ) = c + 1 := Fin.val_succ c
  -- the four double sums of the enlarged grid
  have eA : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      indLt a b (insertPoint c.succ j.succ x a) (insertPoint c.succ j.succ x b) =
      indLt (c + 1) (c + 1) (j + 1) (j + 1)
        + ∑ b : Fin n, indLt (c + 1) (shiftAbove (c + 1) b) (j + 1) (shiftAbove (j + 1) (x b))
        + ∑ a : Fin n, indLt (shiftAbove (c + 1) a) (c + 1) (shiftAbove (j + 1) (x a)) (j + 1)
        + ∑ a : Fin n, ∑ b : Fin n, indLt a b (x a) (x b) := by
    rw [sum_sum_succAbove _ c.succ c.succ]
    simp only [hs, hxs, hxc, hcv, indLt_state_state]
  have eB : ∑ a : Fin (n + 1), ∑ i : Fin (n + 1),
      indLe a i (insertPoint c.succ j.succ x a) (f' i) =
      indLe (c + 1) p (j + 1) t
        + ∑ i : Fin n, indLe (c + 1) (shiftAbove p i) (j + 1) (splitVal j t' (f i))
        + ∑ a : Fin n, indLe (shiftAbove (c + 1) a) p (shiftAbove (j + 1) (x a)) t
        + ∑ a : Fin n, ∑ i : Fin n, indLe a i (x a) (f i) := by
    rw [sum_sum_succAbove _ c.succ p]
    simp only [hs, hg, hxs, hxc, hfv, hfp, hcv, indLe_state_mark _ _ _ _ hpv htv']
  have eC : ∑ i : Fin (n + 1), ∑ b : Fin (n + 1),
      indLt i b (f' i) (insertPoint c.succ j.succ x b) =
      indLt p (c + 1) t (j + 1)
        + ∑ b : Fin n, indLt p (shiftAbove (c + 1) b) t (shiftAbove (j + 1) (x b))
        + ∑ i : Fin n, indLt (shiftAbove p i) (c + 1) (splitVal j t' (f i)) (j + 1)
        + ∑ i : Fin n, ∑ b : Fin n, indLt i b (f i) (x b) := by
    rw [sum_sum_succAbove _ p c.succ]
    simp only [hs, hg, hxs, hxc, hfv, hfp, hcv, indLt_mark_state _ _ _ _ hpv htv']
  have eD : ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), indLt i k (f' i) (f' k) =
      indLt p p t t
        + ∑ k : Fin n, indLt p (shiftAbove p k) t (splitVal j t' (f k))
        + ∑ i : Fin n, indLt (shiftAbove p i) p (splitVal j t' (f i)) t
        + ∑ i : Fin n, ∑ k : Fin n, indLt i k (f i) (f k) := by
    rw [sum_sum_succAbove _ p p]
    simp only [hg, hfv, hfp, indLt_mark_mark _ _ _ htv']
  -- the terms with the new point or the new decoration cancel
  have h1 : ∑ b : Fin n, indLt (c + 1) (shiftAbove (c + 1) b) (j + 1) (shiftAbove (j + 1) (x b))
      + ∑ a : Fin n, indLt (shiftAbove (c + 1) a) (c + 1) (shiftAbove (j + 1) (x a)) (j + 1)
      - ∑ a : Fin n, indLe (shiftAbove (c + 1) a) p (shiftAbove (j + 1) (x a)) t
      - ∑ b : Fin n, indLt p (shiftAbove (c + 1) b) t (shiftAbove (j + 1) (x b)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun a _ => indLt_state_new _ _ _ _ _ hpv htv _ _
  have h2 : ∑ k : Fin n, indLt p (shiftAbove p k) t (splitVal j t' (f k))
      + ∑ i : Fin n, indLt (shiftAbove p i) p (splitVal j t' (f i)) t
      - ∑ i : Fin n, indLe (c + 1) (shiftAbove p i) (j + 1) (splitVal j t' (f i))
      - ∑ i : Fin n, indLt (shiftAbove p i) (c + 1) (splitVal j t' (f i)) (j + 1) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => indLt_mark_new _ _ _ _ _ hpv htv _ _
  have h3 := indLt_new_new c j p t t' hpv htv
  have hcond : ((p : ℕ) = c + 1 ∧ (t : ℕ) = j + 1 ∨ (p : ℕ) = c ∧ (t : ℕ) = j) ↔
      (p = c.succ ∧ t = j.succ) ∨ (p = c.castSucc ∧ t = j.castSucc) := by
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  rw [maslovSum_eq, maslovSum_eq, eA, eB, eC, eD]
  rw [if_congr hcond rfl rfl] at h3
  linarith

namespace Diagram

variable {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n} {p rO rX : Fin (n + 1)}

/-- First pattern: inserting the new lattice point lowers the Maslov function by one. -/
theorem StabX.maslov_insertPoint_of_blockOne (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (x : Equiv.Perm (Fin n)) :
    G'.maslov (insertPoint (G.X.symm j).succ j.succ x) = G.maslov x - 1 := by
  have hB' := hB.2.2
  rw [h.O_new] at hB'
  rw [maslov_eq_maslovSum, maslov_eq_maslovSum,
    maslovSum_insertPoint G.O G'.O x (G.X.symm j) j p rX rO h.col
      (h.rows.symm.imp And.symm And.symm) h.O_succAbove h.O_new, if_pos hB']
  ring

/-- Second pattern: inserting the new lattice point keeps the Maslov function. -/
theorem StabX.maslov_insertPoint_of_blockTwo (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) (x : Equiv.Perm (Fin n)) :
    G'.maslov (insertPoint (G.X.symm j).succ j.succ x) = G.maslov x := by
  have hB' := hB.2.2
  rw [h.O_new] at hB'
  have hne : ¬ ((p = (G.X.symm j).succ ∧ rX = j.succ) ∨
      (p = (G.X.symm j).castSucc ∧ rX = j.castSucc)) := by
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hB' ⊢
    omega
  rw [maslov_eq_maslovSum, maslov_eq_maslovSum,
    maslovSum_insertPoint G.O G'.O x (G.X.symm j) j p rX rO h.col
      (h.rows.symm.imp And.symm And.symm) h.O_succAbove h.O_new, if_neg hne, sub_zero]

end Diagram

end Grid
