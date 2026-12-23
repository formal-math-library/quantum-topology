/-
Sums of two grid diagrams at squares with an `O`, their glued states, and two-chains between them.
-/
import Canon.Lemmas.Grid.ConnectedSum.Domain
import Canon.Lemmas.Grid.Torsion.BlockSum

/-!
# Sums at corners

Let `G₁` have size `o + 1` with an `O` in its top right square and `G₂` size `k` with an `O` in
its lower left square.  Their corner sum has size `o + 1 + k`: the two diagrams share the square
`(o, o)`, the first line of `G₂` is doubled to the last line, and the `X`s of the two lines `o`
and `o + k` are exchanged.  A pair of states glues to a block state and to a strip state.  A
two-chain between glued states restricts to two-chains between the states of the summands, and
is determined by these and its values at the three squares where the last line meets `o` and
itself.

## Main definitions

* `Grid.Diagram.IsCornerSum`: the sum.
* `Grid.glue`: the glued states.
* `Grid.leftPart`, `Grid.rightPart`: the restrictions of a two-chain.

## Main results

* `Grid.JoinsStates.leftPart`, `Grid.JoinsStates.rightPart`.
* `Grid.Diagram.IsCornerSum.sum_O`, `Grid.Diagram.IsCornerSum.sum_X`: the numbers of marks.

This file contains lemmas and auxiliary definitions for them only.
-/

open Fin Finset

namespace Grid

open Diagram

variable {o k : ℕ}

/-- A line of the second summand, the first one being the last line. -/
def cornerLine (c : Fin k) : Fin (o + 1 + k) :=
  natAdd (o + 1) (prevLine c)

/-- A line of the second summand, the first one being the line `o`. -/
def blockLine (c : Fin k) : Fin (o + 1 + k) :=
  ⟨o + c, by omega⟩

/-- A permutation of the lines of the second summand, the first line being put last. -/
def lineConj (y : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  (finRotate k).symm * y * finRotate k

/-- The conjugation on a line. -/
theorem lineConj_prevLine (y : Equiv.Perm (Fin k)) (c : Fin k) :
    lineConj y (prevLine c) = prevLine (y c) := by
  simp only [lineConj, prevLine, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

variable [NeZero k]

/-- The number of a corner line. -/
theorem val_cornerLine (c : Fin k) :
    (cornerLine c : Fin (o + 1 + k)).val = if c = 0 then o + k else o + c := by
  have hv := val_prevLine c
  have := NeZero.pos k
  simp only [cornerLine, val_natAdd, hv, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> omega

omit [NeZero k] in
/-- The number of a block line. -/
theorem val_blockLine (c : Fin k) : (blockLine c : Fin (o + 1 + k)).val = o + c :=
  rfl

/-- Off the first line the two agree. -/
theorem blockLine_eq_cornerLine {c : Fin k} (h : c ≠ 0) :
    (blockLine c : Fin (o + 1 + k)) = cornerLine c :=
  Fin.ext (by rw [val_cornerLine, if_neg h, val_blockLine])

/-- The first block line is the line `o`. -/
theorem blockLine_zero : (blockLine (0 : Fin k) : Fin (o + 1 + k)) = castAdd k (last o) :=
  Fin.ext (by simp [val_blockLine])

omit [NeZero k] in
/-- Sums over all lines. -/
theorem sum_lines {M : Type*} [AddCommMonoid M] (f : Fin (o + 1 + k) → M) :
    ∑ i, f i = ∑ i, f (castAdd k i) + ∑ c, f (cornerLine c) := by
  rw [Fin.sum_univ_add]
  congr 1
  exact (Equiv.sum_comp (finRotate k).symm fun j => f (natAdd (o + 1) j)).symm

/-- The glued states: the block state and, with the points on the last column and on the first
row exchanged, the strip state. -/
def glue (σ : Bool) (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (o + 1 + k)) :=
  if σ then blockPerm x (lineConj y) * Equiv.swap (castAdd k (x.symm 0)) (cornerLine 0)
  else blockPerm x (lineConj y)

variable {σ σ' : Bool} {x x' : Equiv.Perm (Fin (o + 1))} {y y' : Equiv.Perm (Fin k)}

omit [NeZero k] in
/-- The lines of the summands are different. -/
theorem castAdd_ne_cornerLine (i : Fin (o + 1)) (c : Fin k) :
    castAdd k i ≠ cornerLine c :=
  (castAdd_lt_natAdd _ _).ne

omit [NeZero k] in
/-- Corner lines are different. -/
theorem cornerLine_injective :
    Function.Injective (cornerLine : Fin k → Fin (o + 1 + k)) :=
  (natAdd_injective _ _).comp (finRotate k).symm.injective

/-- The glued states on the first lines. -/
theorem glue_castAdd (i : Fin (o + 1)) :
    glue σ x y (castAdd k i) =
      if σ ∧ x i = 0 then cornerLine (y 0) else castAdd k (x i) := by
  cases σ
  · simp [glue]
  · simp only [glue, if_true, true_and, Equiv.Perm.mul_apply]
    split_ifs with h
    · rw [← h, Equiv.symm_apply_apply, Equiv.swap_apply_left, cornerLine, blockPerm_natAdd,
        lineConj_prevLine]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne
        (fun e => h (by rw [castAdd_injective _ _ e, Equiv.apply_symm_apply]))
        (castAdd_ne_cornerLine i 0), blockPerm_castAdd]

/-- The glued states on the other lines. -/
theorem glue_cornerLine (c : Fin k) :
    glue σ x y (cornerLine c) =
      if σ ∧ c = 0 then castAdd k 0 else cornerLine (y c) := by
  cases σ
  · simp only [glue, Bool.false_eq_true, if_false, false_and, cornerLine, blockPerm_natAdd,
      lineConj_prevLine]
  · simp only [glue, if_true, true_and, Equiv.Perm.mul_apply]
    split_ifs with h
    · subst h
      rw [Equiv.swap_apply_right, blockPerm_castAdd, Equiv.apply_symm_apply]
    · rw [Equiv.swap_apply_of_ne_of_ne (castAdd_ne_cornerLine _ _).symm
        (fun e => h (cornerLine_injective e)), cornerLine, blockPerm_natAdd, lineConj_prevLine]
      rfl

omit [NeZero k] in
/-- The count left of the last line. -/
theorem swCount_eq_of_last {n : ℕ} {c : Fin n} (hc : ∀ i, i ≤ c) (z : Equiv.Perm (Fin n))
    (r : Fin n) : swCount z c r = ∑ u, if u ≤ r then (1 : ℤ) else 0 := by
  rw [← Equiv.sum_comp z fun u => if u ≤ r then (1 : ℤ) else 0]
  simp [swCount, hc]

omit [NeZero k] in
/-- The count below the last line. -/
theorem swCount_eq_of_last_row {n : ℕ} {r : Fin n} (hr : ∀ i, i ≤ r) (z : Equiv.Perm (Fin n))
    (c : Fin n) : swCount z c r = ∑ i, if i ≤ c then (1 : ℤ) else 0 := by
  simp [swCount, hr]

/-- All lines are at most the last one. -/
theorem le_cornerLine_zero (i : Fin (o + 1 + k)) : i ≤ cornerLine (0 : Fin k) := by
  rw [Fin.le_def, val_cornerLine, if_pos rfl]
  omega

omit [NeZero k] in
/-- The first lines are below the others. -/
theorem castAdd_le_castAdd_iff (i c : Fin (o + 1)) :
    castAdd k i ≤ castAdd k c ↔ i ≤ c :=
  Iff.rfl

omit [NeZero k] in
/-- The other lines are not below the first. -/
theorem not_cornerLine_le_castAdd (j : Fin k) (c : Fin (o + 1)) :
    ¬ cornerLine j ≤ castAdd k c :=
  not_le.2 (castAdd_lt_natAdd _ _)

/-- The lines below a block line. -/
theorem cornerLine_le_blockLine_iff (j c : Fin k) :
    (cornerLine j : Fin (o + 1 + k)) ≤ blockLine c ↔ j ≠ 0 ∧ j ≤ c := by
  rw [Fin.le_def, val_cornerLine, val_blockLine]
  split_ifs with h
  · have := c.isLt
    simp only [h, ne_eq, not_true, false_and, iff_false]
    omega
  · simp only [ne_eq, h, not_false_eq_true, true_and, Fin.le_def]
    omega

omit [NeZero k] in
/-- The first lines are below every block line. -/
theorem castAdd_le_blockLine (i : Fin (o + 1)) (c : Fin k) :
    castAdd k i ≤ blockLine c := by
  rw [Fin.le_def, val_castAdd]
  simp only [blockLine]
  omega

/-- The count in the first summand. -/
theorem swCount_glue_left (c r : Fin (o + 1)) :
    swCount (glue σ x y) (castAdd k c) (castAdd k r) =
      swCount x c r - if σ ∧ x.symm 0 ≤ c then 1 else 0 := by
  rw [swCount, sum_lines]
  simp only [castAdd_le_castAdd_iff, not_cornerLine_le_castAdd, false_and, if_false,
    Finset.sum_const_zero, add_zero]
  rw [show (if σ ∧ x.symm 0 ≤ c then (1 : ℤ) else 0) =
    ∑ i, if i = x.symm 0 then (if σ ∧ i ≤ c then 1 else 0) else 0 by simp, swCount,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [glue_castAdd]
  by_cases hi : i = x.symm 0
  · subst hi
    cases σ <;> by_cases hc : x.symm 0 ≤ c <;>
      simp [hc, not_cornerLine_le_castAdd, castAdd_le_castAdd_iff]
  · have : x i ≠ 0 := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [this, hi, castAdd_le_castAdd_iff]

/-- The count in the second summand. -/
theorem swCount_glue_right (c r : Fin k) :
    swCount (glue σ x y) (blockLine c) (blockLine r) =
      (o : ℤ) + swCount y c r - (if y.symm 0 ≤ c then 1 else 0) +
        if σ then 0 else (1 - (if y 0 ≤ r then 1 else 0) + if y 0 = 0 then 1 else 0) := by
  rw [swCount, sum_lines]
  have hleft : ∑ i, (if castAdd k i ≤ blockLine c ∧ glue σ x y (castAdd k i) ≤ blockLine r
      then (1 : ℤ) else 0) = o + 1 -
        (if σ then 1 - (if y 0 ≠ 0 ∧ y 0 ≤ r then 1 else 0) else 0) := by
    rw [show ((o : ℤ) + 1) = ∑ _i : Fin (o + 1), 1 by simp,
      show (if σ then 1 - (if y 0 ≠ 0 ∧ y 0 ≤ r then 1 else 0 : ℤ) else 0) =
        ∑ i, if i = x.symm 0 then (if σ then 1 - (if y 0 ≠ 0 ∧ y 0 ≤ r then 1 else 0 : ℤ) else 0)
          else 0 by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [glue_castAdd]
    by_cases hi : i = x.symm 0
    · subst hi
      cases σ <;> by_cases h : y 0 ≠ 0 ∧ y 0 ≤ r <;>
        simp_all [castAdd_le_blockLine, cornerLine_le_blockLine_iff]
    · have : x i ≠ 0 := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      simp [this, hi, castAdd_le_blockLine]
  have hright : ∑ j, (if cornerLine j ≤ (blockLine c : Fin (o + 1 + k)) ∧
      glue σ x y (cornerLine j) ≤ blockLine r then (1 : ℤ) else 0) =
      swCount y c r - (if y 0 ≤ r then 1 else 0) -
        ∑ j, if j = y.symm 0 then (if j ≠ 0 ∧ j ≤ c then (1 : ℤ) else 0) else 0 := by
    rw [show (if y 0 ≤ r then (1 : ℤ) else 0) =
        ∑ j, if j = 0 then (if y j ≤ r then (1 : ℤ) else 0) else 0 by simp, swCount,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [glue_cornerLine]
    by_cases hj : j = 0
    · subst hj
      have : ¬ (cornerLine (0 : Fin k) : Fin (o + 1 + k)) ≤ blockLine c := fun h =>
        ((cornerLine_le_blockLine_iff 0 c).1 h).1 rfl
      simp only [this, false_and, if_false, Fin.zero_le, true_and, ne_eq, not_true, if_true,
        ite_self, sub_self]
    · have hy : j = y.symm 0 ↔ y j = 0 := by rw [Equiv.eq_symm_apply]
      simp only [hj, and_false, if_false, hy, sub_zero, cornerLine_le_blockLine_iff, ne_eq,
        not_false_eq_true, true_and]
      by_cases h0 : y j = 0
      · simp [h0]
      · simp [h0]
  rw [hleft, hright, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have h0 : y.symm 0 = 0 ↔ y 0 = 0 := by rw [Equiv.symm_apply_eq, eq_comm]
  cases σ <;> by_cases h1 : y 0 = 0 <;> by_cases h2 : y.symm 0 ≤ c <;>
    by_cases h3 : y 0 ≤ r <;> simp_all
  all_goals ring

/-- The count to the right of the first summand. -/
theorem swCount_glue_blockLine_castAdd (c : Fin k) (r : Fin (o + 1)) :
    swCount (glue σ x y) (blockLine c) (castAdd k r) =
      swCount (glue σ x y) (castAdd k (last o)) (castAdd k r) := by
  rw [swCount, swCount, sum_lines, sum_lines]
  congr 1
  · simp [castAdd_le_blockLine, castAdd_le_castAdd_iff, Fin.le_last]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [glue_cornerLine]
    by_cases hj : j = 0
    · simp [hj, not_cornerLine_le_castAdd, cornerLine_le_blockLine_iff]
    · simp [hj, not_cornerLine_le_castAdd]

/-- The count above the first summand. -/
theorem swCount_glue_castAdd_last (r : Fin (o + 1)) :
    swCount (glue σ x y) (castAdd k (last o)) (castAdd k r) =
      ∑ u, (if u ≤ r then (1 : ℤ) else 0) - if σ then 1 else 0 := by
  rw [swCount_glue_left, swCount_eq_of_last Fin.le_last]
  cases σ <;> simp [Fin.le_last]

/-- The restriction of a two-chain to the first summand. -/
def leftPart (o k : ℕ) :
    (Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ) →+ (Fin (o + 1) × Fin (o + 1) → ℤ) where
  toFun D p := D (castAdd k p.1, castAdd k p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The restriction of a two-chain to the second summand. -/
def rightPart (o k : ℕ) :
    (Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ) →+ (Fin k × Fin k → ℤ) where
  toFun D p := D (blockLine p.1, blockLine p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The shared square. -/
abbrev sharedCell (o k : ℕ) : Fin (o + 1 + k) × Fin (o + 1 + k) :=
  (castAdd k (last o), castAdd k (last o))

/-- The square where the last lines meet. -/
abbrev doubleCell (o k : ℕ) [NeZero k] : Fin (o + 1 + k) × Fin (o + 1 + k) :=
  (cornerLine 0, cornerLine 0)

/-- The square of the last column on the row `o`. -/
abbrev rightCell (o k : ℕ) [NeZero k] : Fin (o + 1 + k) × Fin (o + 1 + k) :=
  (cornerLine 0, castAdd k (last o))

/-- The square of the column `o` on the last row. -/
abbrev upperCell (o k : ℕ) [NeZero k] : Fin (o + 1 + k) × Fin (o + 1 + k) :=
  (castAdd k (last o), cornerLine 0)

variable {D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ}

/-- The two parts share a value. -/
theorem rightPart_zero_zero (D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ) :
    rightPart o k D (0, 0) = D (sharedCell o k) := by
  simp [rightPart, blockLine_zero]

namespace JoinsStates

variable (h : JoinsStates (glue σ x y) (glue σ' x' y') D)
include h

/-- **The first part joins the first states.** -/
theorem leftPart : JoinsStates x x' (Grid.leftPart o k D) := by
  obtain ⟨α, β, h⟩ := h
  refine ⟨fun c => α (castAdd k c) - (if σ ∧ x.symm 0 ≤ c then 1 else 0) +
    if σ' ∧ x'.symm 0 ≤ c then 1 else 0, fun r => β (castAdd k r), fun c r => ?_⟩
  change D (_, _) = _
  rw [h, swCount_glue_left, swCount_glue_left]
  ring

/-- **The second part joins the second states.** -/
theorem rightPart : JoinsStates y y' (Grid.rightPart o k D) := by
  obtain ⟨α, β, h⟩ := h
  refine ⟨fun c => α (blockLine c) - (if y.symm 0 ≤ c then 1 else 0) +
      if y'.symm 0 ≤ c then 1 else 0,
    fun r => β (blockLine r) +
      (if σ then 0 else (1 - (if y 0 ≤ r then 1 else 0) + if y 0 = 0 then 1 else 0)) -
      if σ' then 0 else (1 - (if y' 0 ≤ r then 1 else 0) + if y' 0 = 0 then 1 else 0),
    fun c r => ?_⟩
  change D (_, _) = _
  rw [h, swCount_glue_right, swCount_glue_right]
  ring

/-- The values to the right of the first summand. -/
theorem apply_blockLine_castAdd (c : Fin k) (r : Fin (o + 1)) :
    D (blockLine c, castAdd k r) = Grid.leftPart o k D (last o, r) +
      Grid.rightPart o k D (c, 0) - D (sharedCell o k) := by
  obtain ⟨α, β, h⟩ := h
  simp only [Grid.leftPart, Grid.rightPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk, blockLine_zero,
    sharedCell, h, swCount_glue_blockLine_castAdd, swCount_glue_castAdd_last, Fin.le_last]
  ring

/-- The values on the last row above the second summand. -/
theorem apply_blockLine_top (c : Fin k) :
    D (blockLine c, cornerLine 0) =
      Grid.rightPart o k D (c, 0) + D (upperCell o k) - D (sharedCell o k) := by
  obtain ⟨α, β, h⟩ := h
  simp only [Grid.rightPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk, blockLine_zero, sharedCell,
    upperCell, h, swCount_eq_of_last_row le_cornerLine_zero, swCount_glue_blockLine_castAdd]
  ring

/-- The values on the last column beside the first summand. -/
theorem apply_top_castAdd (r : Fin (o + 1)) :
    D (cornerLine 0, castAdd k r) =
      Grid.leftPart o k D (last o, r) + D (rightCell o k) - D (sharedCell o k) := by
  obtain ⟨α, β, h⟩ := h
  simp only [Grid.leftPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sharedCell, rightCell, h,
    swCount_eq_of_last le_cornerLine_zero, swCount_glue_castAdd_last]
  ring

/-- The four squares between the summands. -/
theorem apply_doubleCell :
    D (doubleCell o k) = D (rightCell o k) + D (upperCell o k) - D (sharedCell o k) +
      (if σ' then 1 else 0) - if σ then 1 else 0 := by
  obtain ⟨α, β, h⟩ := h
  simp only [sharedCell, rightCell, upperCell, doubleCell, h,
    swCount_eq_of_last le_cornerLine_zero, swCount_eq_of_last_row le_cornerLine_zero,
    swCount_glue_castAdd_last]
  ring

end JoinsStates

namespace Diagram

/-- The diagram is the sum of `G₁` and `G₂` at their squares `(o, o)` and `(0, 0)`. -/
structure IsCornerSum (G : Diagram (o + 1 + k)) (G₁ : Diagram (o + 1)) (G₂ : Diagram k) : Prop where
  /-- The first diagram has an `O` in the top right square. -/
  O_last : G₁.O (last o) = last o
  /-- The second has an `O` in the lower left square. -/
  O_zero : G₂.O 0 = 0
  /-- The `O`s are those of the two diagrams. -/
  O_eq : G.O = blockPerm G₁.O (lineConj G₂.O)
  /-- The `X`s of the two joined columns are exchanged. -/
  X_eq : G.X = blockPerm G₁.X (lineConj G₂.X) *
    Equiv.swap (castAdd k (last o)) (cornerLine 0)

variable {G : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)} {G₂ : Diagram k}
  (hG : G.IsCornerSum G₁ G₂)
include hG

/-- The `O`s of the first summand. -/
theorem IsCornerSum.O_castAdd (i : Fin (o + 1)) : G.O (castAdd k i) = castAdd k (G₁.O i) := by
  rw [hG.O_eq, blockPerm_castAdd]

/-- The `O`s of the second summand. -/
theorem IsCornerSum.O_cornerLine (c : Fin k) : G.O (cornerLine c) = cornerLine (G₂.O c) := by
  rw [hG.O_eq, cornerLine, blockPerm_natAdd, lineConj_prevLine]
  rfl

/-- The `X`s of the first summand. -/
theorem IsCornerSum.X_castAdd (i : Fin (o + 1)) :
    G.X (castAdd k i) = if i = last o then cornerLine (G₂.X 0) else castAdd k (G₁.X i) := by
  rw [hG.X_eq, Equiv.Perm.mul_apply]
  split_ifs with h
  · rw [h, Equiv.swap_apply_left, cornerLine, blockPerm_natAdd, lineConj_prevLine]
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (castAdd_injective _ _ e))
      (castAdd_ne_cornerLine _ _), blockPerm_castAdd]

/-- The `X`s of the second summand. -/
theorem IsCornerSum.X_cornerLine (c : Fin k) :
    G.X (cornerLine c) = if c = 0 then castAdd k (G₁.X (last o)) else cornerLine (G₂.X c) := by
  rw [hG.X_eq, Equiv.Perm.mul_apply]
  split_ifs with h
  · rw [h, Equiv.swap_apply_right, blockPerm_castAdd]
  · rw [Equiv.swap_apply_of_ne_of_ne (castAdd_ne_cornerLine _ _).symm
      (fun e => h (cornerLine_injective e)), cornerLine, blockPerm_natAdd, lineConj_prevLine]
    rfl

/-- The second summand has no `X` in the shared square. -/
theorem IsCornerSum.X_zero_ne : G₂.X 0 ≠ 0 :=
  fun h => G₂.O_ne_X 0 (hG.O_zero.trans h.symm)

variable {D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ}

/-- **The `O`s in a two-chain.** -/
theorem IsCornerSum.sum_O (D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ) :
    ∑ i, D (i, G.O i) = ∑ i, Grid.leftPart o k D (i, G₁.O i) +
      ∑ c, Grid.rightPart o k D (c, G₂.O c) - D (sharedCell o k) + D (doubleCell o k) := by
  rw [sum_lines]
  have h : ∑ c, D (cornerLine c, G.O (cornerLine c)) -
      ∑ c, Grid.rightPart o k D (c, G₂.O c) = D (doubleCell o k) - D (sharedCell o k) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single (0 : Fin k)]
    · rw [hG.O_cornerLine, hG.O_zero, rightPart_zero_zero]
    · intro c hc
      have hOc : G₂.O c ≠ 0 := fun e => hc (G₂.O.injective (e.trans hG.O_zero.symm))
      rw [hG.O_cornerLine]
      simp [Grid.rightPart, blockLine_eq_cornerLine hc, blockLine_eq_cornerLine hOc]
  simp only [hG.O_castAdd, Grid.leftPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h ⊢
  linarith

/-- **The `X`s in a two-chain.** -/
theorem IsCornerSum.sum_X {σ σ' : Bool} {x x' : Equiv.Perm (Fin (o + 1))}
    {y y' : Equiv.Perm (Fin k)} (h : JoinsStates (glue σ x y) (glue σ' x' y') D) :
    ∑ i, D (i, G.X i) = ∑ i, Grid.leftPart o k D (i, G₁.X i) +
      ∑ c, Grid.rightPart o k D (c, G₂.X c) + D (rightCell o k) + D (upperCell o k) -
        2 * D (sharedCell o k) := by
  rw [sum_lines]
  have h1 : ∑ i, D (castAdd k i, G.X (castAdd k i)) -
      ∑ i, Grid.leftPart o k D (i, G₁.X i) =
      Grid.rightPart o k D (0, G₂.X 0) - Grid.leftPart o k D (last o, G₁.X (last o)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single (last o)]
    · rw [hG.X_castAdd, if_pos rfl]
      simp [Grid.rightPart, blockLine_zero, blockLine_eq_cornerLine hG.X_zero_ne]
    · intro i hi
      rw [hG.X_castAdd, if_neg hi]
      simp [Grid.leftPart]
  obtain ⟨j, hj⟩ := G₂.X.surjective 0
  have hj0 : j ≠ 0 := fun e => hG.X_zero_ne (e ▸ hj)
  have h2 : ∑ c, D (cornerLine c, G.X (cornerLine c)) -
      ∑ c, Grid.rightPart o k D (c, G₂.X c) =
      (D (cornerLine 0, castAdd k (G₁.X (last o))) - Grid.rightPart o k D (0, G₂.X 0)) +
        (D (blockLine j, cornerLine 0) - Grid.rightPart o k D (j, 0)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add (0 : Fin k) j hj0.symm]
    · rw [hG.X_cornerLine, if_pos rfl, hG.X_cornerLine, if_neg hj0, hj,
        blockLine_eq_cornerLine hj0]
    · rintro c ⟨hc, hcj⟩
      have hXc : G₂.X c ≠ 0 := fun e => hcj (G₂.X.injective (e.trans hj.symm))
      rw [hG.X_cornerLine, if_neg hc]
      simp [Grid.rightPart, blockLine_eq_cornerLine hc, blockLine_eq_cornerLine hXc]
  have e1 := h.apply_blockLine_top j
  have e2 := h.apply_top_castAdd (G₁.X (last o))
  linarith

end Diagram

end Grid
