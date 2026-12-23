/-
The grid states of a stabilized grid diagram that pass through the centre of the block, and the
empty rectangles joining them.
-/
import Canon.Lemmas.Grid.ColumnExpansion
import Canon.Lemmas.Grid.RectSum
import Canon.Grid.Moves

/-!
# The destabilized grid inside a stabilized grid

A stabilization of a grid diagram `G` of grid number `n` splits the row `j` and inserts a column
`p` next to the column `c` of the `X` of that row.  In the new diagram `G'` the four squares
around the point where the vertical circle `c.succ` meets the horizontal circle `j.succ` hold the
new `O`, the new `X` and the old `X` of the row `j`.  The grid states of `G'` through that point
are the states of `G` with the point inserted (`Grid.insertPoint`), and this file shows that the
empty rectangles joining two such states are the empty rectangles of `G` that do not contain the
square `(c, j)`, with the same multiplicities at the decorations.

## Main definitions

* `Grid.insertPoint v h x`: the state of size `n + 1` through the point `(v, h)` whose other
  points are those of the state `x` of size `n`.
* `Grid.Diagram.stabEmbed k p c j`: the linear map carrying the generator `U^m x` of `G` to the
  generator of `G'` with the point `(c.succ, j.succ)` inserted into `x`, the exponents moved
  along `p.succAbove`, and exponent `0` for the variable of the new column.

## Main results

* `Grid.emptyAt_insertPoint`: emptiness of a rectangle between states with an inserted point.
* `Grid.colChain_insertPoint`: its multiplicities.
* `Grid.Diagram.chainCond_insertPoint`, `Grid.Diagram.chainExponent_insertPoint`: the conditions
  at the decorations and the exponents of such a rectangle are those of the rectangle of `G`.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-! ### Arcs and an inserted circle -/

/-- Inserting a circle does not change the open cyclic intervals between the old circles. -/
theorem inOpenArc_succAbove (v : Fin (n + 1)) {a b i : Fin n} :
    InOpenArc (v.succAbove a) (v.succAbove b) (v.succAbove i) ↔ InOpenArc a b i := by
  unfold InOpenArc
  simp only [Fin.succAbove_lt_succAbove_iff]

/-- Inserting a circle does not change the half-open cyclic intervals between the old circles. -/
theorem inArc_succAbove (v : Fin (n + 1)) {a b i : Fin n} :
    InArc (v.succAbove a) (v.succAbove b) (v.succAbove i) ↔ InArc a b i := by
  unfold InArc
  simp only [Fin.succAbove_lt_succAbove_iff, Fin.succAbove_le_succAbove_iff]

/-- An old circle comes before the circle inserted just after the circle `c` exactly when it is
not after `c`. -/
theorem succAbove_succ_lt_iff {c a : Fin n} : c.succ.succAbove a < c.succ ↔ a ≤ c := by
  rw [Fin.succAbove_lt_iff_castSucc_lt, Fin.castSucc_lt_succ_iff]

/-- An old circle comes after the circle inserted just after the circle `c` exactly when it is
after `c`. -/
theorem succ_lt_succAbove_succ_iff {c b : Fin n} : c.succ < c.succ.succAbove b ↔ c < b := by
  rw [Fin.lt_succAbove_iff_le_castSucc, Fin.succ_le_castSucc_iff]

/-- The circle inserted just after the circle `c` lies strictly between two old circles exactly
when the interval `c` lies on the half-open cyclic interval between them. -/
theorem inOpenArc_succAbove_succ {c a b : Fin n} :
    InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) c.succ ↔ InArc a b c := by
  unfold InOpenArc InArc
  rw [Fin.succAbove_lt_succAbove_iff, succAbove_succ_lt_iff, succ_lt_succAbove_succ_iff]

/-- The interval that begins at the circle inserted just after the circle `c` lies on the
half-open cyclic interval between two old circles exactly when the interval `c` does. -/
theorem inArc_succAbove_succ {c a b : Fin n} :
    InArc (c.succ.succAbove a) (c.succ.succAbove b) c.succ ↔ InArc a b c := by
  unfold InArc
  rw [Fin.succAbove_lt_succAbove_iff, succ_lt_succAbove_succ_iff,
    ← succAbove_succ_lt_iff (c := c) (a := a), le_iff_lt_or_eq]
  have h : c.succ.succAbove a ≠ c.succ := Fin.succAbove_ne _ _
  tauto

/-! ### Inserting a point into a grid state -/

/-- The grid state of size `n + 1` through the point `(v, h)` whose other points are those of the
state `x` of size `n`, the vertical circles other than `v` being numbered along `v.succAbove` and
the horizontal circles other than `h` along `h.succAbove`. -/
def insertPoint (v h : Fin (n + 1)) (x : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' v).trans ((Equiv.optionCongr x).trans (finSuccEquiv' h).symm)

/-- The state with an inserted point passes through that point. -/
@[simp]
theorem insertPoint_apply_self (v h : Fin (n + 1)) (x : Equiv.Perm (Fin n)) :
    insertPoint v h x v = h := by
  simp [insertPoint]

/-- The other points of the state with an inserted point are the points of the old state. -/
@[simp]
theorem insertPoint_apply_succAbove (v h : Fin (n + 1)) (x : Equiv.Perm (Fin n)) (i : Fin n) :
    insertPoint v h x (v.succAbove i) = h.succAbove (x i) := by
  simp [insertPoint]

/-- Inserting a point commutes with exchanging the points on two vertical circles. -/
theorem insertPoint_mul_swap (v h : Fin (n + 1)) (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    insertPoint v h (x * Equiv.swap a b) =
      insertPoint v h x * Equiv.swap (v.succAbove a) (v.succAbove b) := by
  refine Equiv.ext fun i => ?_
  induction i using Fin.succAboveCases v with
  | x =>
    rw [insertPoint_apply_self, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne v a).symm (Fin.succAbove_ne v b).symm,
      insertPoint_apply_self]
  | p i =>
    rw [insertPoint_apply_succAbove, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Fin.succAbove_right_injective.swap_apply, insertPoint_apply_succAbove]

/-- Exchanging the inserted point with another point gives a state that does not pass through
the inserted point. -/
theorem insertPoint_mul_swap_left_apply_ne (v h : Fin (n + 1)) (x : Equiv.Perm (Fin n))
    {b : Fin (n + 1)} (hb : b ≠ v) : (insertPoint v h x * Equiv.swap v b) v ≠ h := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  intro hh
  exact hb ((insertPoint v h x).injective (hh.trans (insertPoint_apply_self v h x).symm))

/-- Exchanging another point with the inserted point gives a state that does not pass through
the inserted point. -/
theorem insertPoint_mul_swap_right_apply_ne (v h : Fin (n + 1)) (x : Equiv.Perm (Fin n))
    {a : Fin (n + 1)} (ha : a ≠ v) : (insertPoint v h x * Equiv.swap a v) v ≠ h := by
  rw [Equiv.swap_comm]
  exact insertPoint_mul_swap_left_apply_ne v h x ha

/-- The rectangle from the state with an inserted point, with its sides on old circles, is empty
exactly when the rectangle of the old state is empty and does not contain the square whose upper
right corner is the inserted point. -/
theorem emptyAt_insertPoint {c j : Fin n} {x : Equiv.Perm (Fin n)} {a b : Fin n} :
    EmptyAt (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b) ↔
      EmptyAt x a b ∧ ¬ (InArc a b c ∧ InArc (x a) (x b) j) := by
  unfold EmptyAt
  rw [Fin.forall_iff_succAbove c.succ]
  simp only [insertPoint_apply_self, insertPoint_apply_succAbove, inOpenArc_succAbove,
    inOpenArc_succAbove_succ]
  tauto

/-! ### The 2-chain of a rectangle of a state with an inserted point -/

/-- A rectangle of the state with an inserted point, with its sides on old circles, has at each
square the multiplicity of the rectangle of the old state at the old square that contains it.
The old square `(i, r)` contains the square `(c.succ.succAbove i, j.succ.succAbove r)` and,
when `i = c`, also the squares of the column that begins at the inserted vertical circle, and,
when `r = j`, also those of the row that begins at the inserted horizontal circle. -/
theorem colChain_insertPoint {c j : Fin n} (x : Equiv.Perm (Fin n)) (a b : Fin n)
    {i r : Fin n} {i' r' : Fin (n + 1)}
    (hi : i' = c.succ.succAbove i ∨ (i' = c.succ ∧ i = c))
    (hr : r' = j.succ.succAbove r ∨ (r' = j.succ ∧ r = j)) :
    colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b) i' r' =
      colChain x a b i r := by
  have h1 : InArc (c.succ.succAbove a) (c.succ.succAbove b) i' ↔ InArc a b i := by
    rcases hi with rfl | ⟨rfl, rfl⟩
    · exact inArc_succAbove _
    · exact inArc_succAbove_succ
  have h2 : InArc (j.succ.succAbove (x a)) (j.succ.succAbove (x b)) r' ↔ InArc (x a) (x b) r := by
    rcases hr with rfl | ⟨rfl, rfl⟩
    · exact inArc_succAbove _
    · exact inArc_succAbove_succ
  simp only [colChain, arcInd, insertPoint_apply_succAbove, h1, h2]

/-! ### The new column and the split row -/

/-- A new column `p` next to the column `p.succAbove c` is the one just before or just after
the vertical circle `c.succ`. -/
theorem eq_castSucc_or_eq_succ_of_adjacent {p : Fin (n + 1)} {c : Fin n}
    (hp : (p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p) :
    p = c.castSucc ∨ p = c.succ := by
  by_cases h : c.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h] at hp
    right
    refine Fin.ext ?_
    have := Fin.lt_def.1 h
    simp only [Fin.val_castSucc, Fin.val_succ] at hp this ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)] at hp
    left
    refine Fin.ext ?_
    have := Fin.le_def.1 (not_lt.1 h)
    simp only [Fin.val_castSucc, Fin.val_succ] at hp this ⊢
    omega

/-- When the new column `p` stands next to the column `p.succAbove c`, the old column `i` is
the column of the enlarged grid that begins at the vertical circle `c.succ.succAbove i`, except
that the old column `c` may be the one that begins at the inserted circle `c.succ`. -/
theorem succAbove_eq_of_adjacent {p : Fin (n + 1)} {c : Fin n}
    (hp : (p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p) (i : Fin n) :
    p.succAbove i = c.succ.succAbove i ∨ (p.succAbove i = c.succ ∧ i = c) := by
  rcases eq_castSucc_or_eq_succ_of_adjacent hp with rfl | rfl
  · by_cases hic : i = c
    · right
      subst hic
      exact ⟨Fin.succAbove_castSucc_self i, rfl⟩
    · left
      rcases lt_or_gt_of_ne hic with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h.le)]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h.le),
          Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h)]
  · exact Or.inl rfl

/-- The new column `p` next to the column `p.succAbove c` begins at the old vertical circle `c`
or at the inserted circle `c.succ`. -/
theorem eq_succAbove_or_eq_succ_of_adjacent {p : Fin (n + 1)} {c : Fin n}
    (hp : (p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p) :
    p = c.succ.succAbove c ∨ (p = c.succ ∧ c = c) := by
  rcases eq_castSucc_or_eq_succ_of_adjacent hp with rfl | rfl
  · exact Or.inl (Fin.succAbove_succ_self c).symm
  · exact Or.inr ⟨rfl, rfl⟩

namespace Diagram

/-- The row to which a decoration of the row `r` goes when the row `j` is split begins at the
horizontal circle `j.succ.succAbove r`, except that a decoration of the row `j` may go to the row
that begins at the inserted circle `j.succ`. -/
theorem splitRow_eq (j : Fin n) {t : Fin (n + 1)} (ht : t = j.castSucc ∨ t = j.succ) (r : Fin n) :
    splitRow j t r = j.succ.succAbove r ∨ (splitRow j t r = j.succ ∧ r = j) := by
  unfold splitRow
  by_cases hr : r = j
  · subst hr
    rw [if_pos rfl]
    rcases ht with rfl | rfl
    · exact Or.inl (Fin.succAbove_succ_self r).symm
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [if_neg hr]
    left
    rcases lt_or_gt_of_ne hr with h | h
    · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h.le)]
    · rw [if_neg (not_lt.2 h.le), Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h)]

variable {G : Diagram n} {G' : Diagram (n + 1)} {j c : Fin n} {p rO rX : Fin (n + 1)}

section Decorations

variable (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
  (hp : (p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p)
  (hO : ∀ i, G'.O (p.succAbove i) = splitRow j rO (G.O i))
  (hX : ∀ i, G'.X (p.succAbove i) = splitRow j rX (G.X i))
  (hOp : G'.O p = rX) (hXp : G'.X p = rO)
  (x : Equiv.Perm (Fin n)) (a b : Fin n)

include hr hp hO in
/-- The multiplicity at the `O` of an old column of a rectangle between states through the
centre of the block. -/
theorem colChain_insertPoint_O (i : Fin n) :
    colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
        (p.succAbove i) (G'.O (p.succAbove i)) = colChain x a b i (G.O i) := by
  rw [hO]
  exact colChain_insertPoint x a b (succAbove_eq_of_adjacent hp i)
    (splitRow_eq j (by tauto) _)

include hr hp hX in
/-- The multiplicity at the `X` of an old column of a rectangle between states through the
centre of the block. -/
theorem colChain_insertPoint_X (i : Fin n) :
    colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
        (p.succAbove i) (G'.X (p.succAbove i)) = colChain x a b i (G.X i) := by
  rw [hX]
  exact colChain_insertPoint x a b (succAbove_eq_of_adjacent hp i)
    (splitRow_eq j (by tauto) _)

include hr hp hOp in
/-- The multiplicity at the new `O` of a rectangle between states through the centre of the
block is its multiplicity at the square `(c, j)` of the old grid. -/
theorem colChain_insertPoint_newO :
    colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
        p (G'.O p) = colChain x a b c j := by
  rw [hOp]
  refine colChain_insertPoint x a b (eq_succAbove_or_eq_succ_of_adjacent hp) ?_
  rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl (Fin.succAbove_succ_self j).symm

include hr hp hXp in
/-- The multiplicity at the new `X` of a rectangle between states through the centre of the
block is its multiplicity at the square `(c, j)` of the old grid. -/
theorem colChain_insertPoint_newX :
    colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
        p (G'.X p) = colChain x a b c j := by
  rw [hXp]
  refine colChain_insertPoint x a b (eq_succAbove_or_eq_succ_of_adjacent hp) ?_
  rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl (Fin.succAbove_succ_self j).symm
  · exact Or.inr ⟨rfl, rfl⟩

include hr hp hO hX hOp hXp in
/-- A rectangle between states through the centre of the block contains no `X` of the stabilized
diagram, and no `O` of the columns in `Z'`, exactly when the rectangle of the old diagram contains
no `X`, and no `O` of the columns in `Z`, the old columns that `Z'` contains. -/
theorem chainCond_insertPoint (hc : G.X c = j) (Z : Finset (Fin n)) (Z' : Finset (Fin (n + 1)))
    (hZ : ∀ i, p.succAbove i ∈ Z' ↔ i ∈ Z) :
    G'.ChainCond Z' 0 (Function.uncurry (colChain (insertPoint c.succ j.succ x)
        (c.succ.succAbove a) (c.succ.succAbove b))) ↔
      G.ChainCond Z 0 (Function.uncurry (colChain x a b)) := by
  have hOi := colChain_insertPoint_O hr hp hO x a b
  have hXi := colChain_insertPoint_X hr hp hX x a b
  have hOn := colChain_insertPoint_newO hr hp hOp x a b
  have hXn := colChain_insertPoint_newX hr hp hXp x a b
  unfold ChainCond
  simp only [funext_iff, Pi.zero_apply, Function.uncurry_apply_pair]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [← hXi, h1]
    · rw [← hOi, h2 _ ((hZ i).2 hi)]
  · rintro ⟨h1, h2⟩
    have hcj : colChain x a b c j = 0 := by
      rw [← hc]
      exact h1 c
    refine ⟨fun i' => ?_, fun i' hi' => ?_⟩
    · induction i' using Fin.succAboveCases p with
      | x => rw [hXn, hcj]
      | p i => rw [hXi, h1]
    · induction i' using Fin.succAboveCases p with
      | x => rw [hOn, hcj]
      | p i => rw [hOi, h2 i ((hZ i).1 hi')]

include hr hp hO hOp in
/-- The exponent vector of a rectangle between states through the centre of the block that does
not contain the square `(c, j)` of the old grid: the exponents of the old rectangle, moved along
`p.succAbove`, and `0` for the variable of the new column. -/
theorem chainExponent_insertPoint (hcj : colChain x a b c j = 0) :
    G'.chainExponent (Function.uncurry (colChain (insertPoint c.succ j.succ x)
        (c.succ.succAbove a) (c.succ.succAbove b))) =
      Fin.insertNth p 0 (G.chainExponent (Function.uncurry (colChain x a b))) := by
  funext i'
  unfold chainExponent
  induction i' using Fin.succAboveCases p with
  | x =>
    rw [Function.uncurry_apply_pair, colChain_insertPoint_newO hr hp hOp, hcj,
      Fin.insertNth_apply_same]
    rfl
  | p i =>
    rw [Function.uncurry_apply_pair, colChain_insertPoint_O hr hp hO,
      Fin.insertNth_apply_succAbove]
    rfl

end Decorations

section Operator

variable (k : Type*) [CommRing k]

/-- The linear map carrying the generator `U^m x` of a grid diagram of grid number `n` to the
generator of the stabilized diagram whose state is `x` with the point `(c.succ, j.succ)`
inserted, and whose exponents are those of `m` moved along `p.succAbove`, with exponent `0` for
the variable of the new column `p`. -/
noncomputable def stabEmbed (p : Fin (n + 1)) (c j : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :=
  Finsupp.lmapDomain k k fun g =>
    (insertPoint c.succ j.succ g.1, (Fin.insertNth p 0 g.2 : Fin (n + 1) → ℕ))

variable {k}

/-- The value of `stabEmbed` on a generator. -/
theorem stabEmbed_single (p : Fin (n + 1)) (c j : Fin n) (x : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) (t : k) :
    stabEmbed k p c j (Finsupp.single (x, m) t) =
      Finsupp.single
        (insertPoint c.succ j.succ x, (Fin.insertNth p 0 m : Fin (n + 1) → ℕ)) t := by
  rw [stabEmbed, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end Operator

end Diagram

end Grid
