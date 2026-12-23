/-
The set-up for the invariance of grid homology under a stabilization next to an `X`.
-/
import Canon.Lemmas.Grid.StabilizationInsert
import Canon.Lemmas.Grid.Swap

/-!
# Stabilization next to an `X`: the set-up

Let the grid diagram `G'`, of grid number `n + 1`, arise from `G` by a stabilization that splits
the row `j` and places the new column `p` next to the column `c` of the `X` of that row
(`Grid.Diagram.StabX`).  The new column is the left or the right half of the old column `c`, cut
by the new vertical circle `c.succ`; the new horizontal circle is `j.succ`.  The four squares
around the lattice point `(c.succ, j.succ)` hold the two `X`s and the `O` of the new column and of
the old `X`, in one of the two patterns `Grid.Diagram.BlockOne` and `Grid.Diagram.BlockTwo`.

The generators of the grid complex of `G'` whose state contains that lattice point span
`Grid.pointSubmodule`, the others span `Grid.pointComplement`.  A grid state of `G` becomes a
grid state of `G'` containing the lattice point by `Grid.insertPoint`
(`Canon.Lemmas.Grid.StabilizationInsert`), and conversely by `Grid.removePoint`.  The two linear
maps between the complexes are `Grid.Diagram.stabEmbed` and `Grid.Diagram.stabProj`.
-/

namespace Grid

variable {n : ℕ}

/-- The grid state of the grid of size `n` obtained from a grid state `x'` of the grid of size
`n + 1` by deleting the vertical circle `a` and the horizontal circle `b`; it is used for the
states `x'` with `x' a = b`. -/
def removePoint (a b : Fin (n + 1)) (x' : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  Equiv.removeNone ((finSuccEquiv' a).symm.trans (x'.trans (finSuccEquiv' b)))

/-- Deleting the inserted point gives the state back. -/
@[simp]
theorem removePoint_insertPoint (a b : Fin (n + 1)) (x : Equiv.Perm (Fin n)) :
    removePoint a b (insertPoint a b x) = x := by
  unfold removePoint insertPoint
  have h : (finSuccEquiv' a).symm.trans (((finSuccEquiv' a).trans
      ((Equiv.optionCongr x).trans (finSuccEquiv' b).symm)).trans (finSuccEquiv' b)) =
      Equiv.optionCongr x := by
    ext1 i
    simp
  rw [h, Equiv.removeNone_optionCongr]

/-- On the old circles, a state through the point `(a, b)` is the state with that point
deleted. -/
theorem succAbove_removePoint (a b : Fin (n + 1)) (x' : Equiv.Perm (Fin (n + 1)))
    (h : x' a = b) (i : Fin n) :
    b.succAbove (removePoint a b x' i) = x' (a.succAbove i) := by
  unfold removePoint
  have h1 : ∃ y, ((finSuccEquiv' a).symm.trans (x'.trans (finSuccEquiv' b))) (some i) = some y := by
    have hne : x' (a.succAbove i) ≠ b := fun h' =>
      Fin.succAbove_ne a i (x'.injective (h'.trans h.symm))
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hne
    exact ⟨y, by simp [← hy]⟩
  have h2 := Equiv.removeNone_some _ h1
  have h3 := congrArg (finSuccEquiv' b).symm h2
  simpa using h3

/-- Inserting the deleted point gives the state back. -/
theorem insertPoint_removePoint (a b : Fin (n + 1)) (x' : Equiv.Perm (Fin (n + 1)))
    (h : x' a = b) : insertPoint a b (removePoint a b x') = x' := by
  ext1 i
  rcases eq_or_ne i a with rfl | hi
  · rw [insertPoint_apply_self, h]
  · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [insertPoint_apply_succAbove, succAbove_removePoint a b x' h]

section Maps

variable (k : Type*) [CommRing k]

/-- The span of the generators `U^m x` whose grid state `x` contains the lattice point on the
vertical circle `a` and the horizontal circle `b`. -/
def pointSubmodule (a b : Fin n) : Submodule k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.supported k k {g | g.1 a = b}

/-- The span of the generators `U^m x` whose grid state `x` does not contain the lattice point on
the vertical circle `a` and the horizontal circle `b`. -/
def pointComplement (a b : Fin n) : Submodule k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.supported k k {g | g.1 a ≠ b}

end Maps

namespace Diagram

/-- The projection of the generators of the grid of size `n + 1` onto those of the grid of size
`n`, a left inverse of `Grid.Diagram.stabEmbed`: a generator `U^m x'` whose state contains the
lattice point `(c.succ, j.succ)` goes to the generator whose state is `x'` with that point
deleted and in which the variable of the old column `i` has the exponent of the column
`p.succAbove i`, the exponent of the new column `p` being added to that of the old column `q`;
the other generators go to zero. -/
noncomputable def stabProj (k : Type*) [CommRing k] (p : Fin (n + 1)) (c j q : Fin n) :
    ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.linearCombination k fun g =>
    if g.1 c.succ = j.succ then
      Finsupp.single (removePoint c.succ j.succ g.1,
        fun i => g.2 (p.succAbove i) + if i = q then g.2 p else 0) (1 : k)
    else 0

/-- The grid diagram `G'`, of grid number `n + 1`, arises from `G` by the stabilization that
splits the row `j` into the rows `j.castSucc` and `j.succ`, sends the `O` of that row to the row
`rO` and its `X` to the row `rX`, and inserts the new column at the position `p`, next to the
column `c = G.X.symm j` of the `X` of the row `j`: the new column is the left half
(`p = c.castSucc`) or the right half (`p = c.succ`) of the old column `c`. -/
structure StabX (G : Diagram n) (G' : Diagram (n + 1)) (j : Fin n) (p rO rX : Fin (n + 1)) :
    Prop where
  /-- The rows `rO` and `rX` are the two rows replacing the row `j`, in one of the two orders. -/
  rows : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)
  /-- The new column is the left or the right half of the column of the `X` of the row `j`. -/
  col : p = (G.X.symm j).castSucc ∨ p = (G.X.symm j).succ
  /-- The old `O`s keep their columns; the one of the row `j` goes to the row `rO`. -/
  O_succAbove : ∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i)
  /-- The old `X`s keep their columns; the one of the row `j` goes to the row `rX`. -/
  X_succAbove : ∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i)
  /-- The `O` of the new column lies in the row `rX`. -/
  O_new : G'.O p = rX
  /-- The `X` of the new column lies in the row `rO`. -/
  X_new : G'.X p = rO

/-- The first pattern of the block of four squares around the lattice point `(c.succ, j.succ)`
of the stabilized diagram `G'`: the two `X`s of the block stand in its upper left and its lower
right square, and the `O` of the new column `p` stands in the upper right square (when `p` is
the right column of the block) or in the lower left one (when `p` is the left column). -/
def BlockOne (G' : Diagram (n + 1)) (p : Fin (n + 1)) (c j : Fin n) : Prop :=
  G'.X c.castSucc = j.succ ∧ G'.X c.succ = j.castSucc ∧
    ((p = c.succ ∧ G'.O p = j.succ) ∨ (p = c.castSucc ∧ G'.O p = j.castSucc))

/-- The second pattern of the block of four squares around the lattice point `(c.succ, j.succ)`
of the stabilized diagram `G'`: the two `X`s of the block stand in its lower left and its upper
right square, and the `O` of the new column `p` stands in the upper left square (when `p` is the
left column of the block) or in the lower right one (when `p` is the right column). -/
def BlockTwo (G' : Diagram (n + 1)) (p : Fin (n + 1)) (c j : Fin n) : Prop :=
  G'.X c.castSucc = j.castSucc ∧ G'.X c.succ = j.succ ∧
    ((p = c.castSucc ∧ G'.O p = j.succ) ∨ (p = c.succ ∧ G'.O p = j.castSucc))

/-- In a stabilization next to an `X`, the old `X` of the split row goes to the row `rX`. -/
theorem StabX.X_succAbove_symm {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n}
    {p rO rX : Fin (n + 1)} (h : G.StabX G' j p rO rX) :
    G'.X (p.succAbove (G.X.symm j)) = rX := by
  rw [h.X_succAbove, Equiv.apply_symm_apply, splitRow, if_pos rfl]

/-- In a stabilization next to an `X`, the old `O` of the split row goes to the row `rO`. -/
theorem StabX.O_succAbove_symm {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n}
    {p rO rX : Fin (n + 1)} (h : G.StabX G' j p rO rX) :
    G'.O (p.succAbove (G.O.symm j)) = rO := by
  rw [h.O_succAbove, Equiv.apply_symm_apply, splitRow, if_pos rfl]

/-- The block of a stabilization next to an `X` has one of the two patterns. -/
theorem StabX.blockOne_or_blockTwo {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n}
    {p rO rX : Fin (n + 1)} (h : G.StabX G' j p rO rX) :
    G'.BlockOne p (G.X.symm j) j ∨ G'.BlockTwo p (G.X.symm j) j := by
  have hX := h.X_succAbove_symm
  have hXp := h.X_new
  have hOp := h.O_new
  rcases h.rows with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h.col with hc | hc
  · right
    rw [hc, Fin.succAbove_castSucc_self] at hX
    exact ⟨by rw [← hc, hXp, h1], by rw [hX, h2], Or.inl ⟨hc, by rw [hOp, h2]⟩⟩
  · left
    rw [hc, Fin.succAbove_succ_self] at hX
    exact ⟨by rw [hX, h2], by rw [← hc, hXp, h1], Or.inl ⟨hc, by rw [hOp, h2]⟩⟩
  · left
    rw [hc, Fin.succAbove_castSucc_self] at hX
    exact ⟨by rw [← hc, hXp, h1], by rw [hX, h2], Or.inr ⟨hc, by rw [hOp, h2]⟩⟩
  · right
    rw [hc, Fin.succAbove_succ_self] at hX
    exact ⟨by rw [hX, h2], by rw [← hc, hXp, h1], Or.inr ⟨hc, by rw [hOp, h2]⟩⟩

end Diagram

end Grid
