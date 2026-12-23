/-
Empty rectangles near a lattice point of the toroidal grid: which of the four cells around the
point a rectangle contains decides whether its two states pass through the point.
-/
import Canon.Lemmas.Grid.ColumnExpansion

/-!
# Empty rectangles at a block of four cells

Let `u₀`, `v₀` be two adjacent columns of the toroidal grid (`u₀ + 1 = v₀`, no wrap-around) and
`g₀`, `h₀` two adjacent rows (`g₀ + 1 = h₀`).  The four cells `(u₀, g₀)`, `(v₀, g₀)`, `(u₀, h₀)`,
`(v₀, h₀)` (south-west, south-east, north-west, north-east) meet in the lattice point of the
vertical circle `v₀` and the horizontal circle `h₀`.  For an empty rectangle `r`, the multiplicities
of `r` at these four cells determine whether the initial state `r.src` and the final state `r.tgt`
pass through that point, that is, whether `r.src v₀ = h₀` and `r.tgt v₀ = h₀`.

This is the local analysis behind the invariance of grid homology under stabilization, where the
four cells are the block created by the stabilization.

## Main results

* `Grid.EmptyRectB.src_apply_eq_of_tgt_apply_eq`, `Grid.EmptyRectB.tgt_apply_eq_of_src_apply_eq`: a
  rectangle without the two cells on one diagonal of the block does not move the point into,
  respectively out of, the states.
* `Grid.EmptyRectB.src_apply_eq_and_tgt_apply_ne`, `Grid.EmptyRectB.tgt_apply_eq_and_src_apply_ne`:
  a rectangle with a corner at the point.
* `Grid.EmptyRectB.src_apply_ne_of_chain_add_eq_one`,
  `Grid.EmptyRectB.tgt_apply_ne_of_chain_add_eq_one`,
  `Grid.EmptyRectB.src_apply_ne_and_tgt_apply_ne`: rectangles whose states avoid the point.
* `Grid.Diagram.src_apply_eq_of_chainCond_zero` and the lemmas after it: for a diagram with two
  `X`s on a diagonal of the block and a column `p` of the block with its `X` and its `O` in the
  rows of the block, whether the two states of an empty rectangle pass through the central point,
  from the conditions `Grid.Diagram.ChainCond` and `Grid.Diagram.ThroughCond` on its 2-chain: the
  rectangle contains no `X` or only that of `p`, and avoids or contains the `O` of `p`.
-/

namespace Grid

variable {n : ℕ}

/-! ### Sides of a rectangle and adjacent circles -/

/-- The multiplicity of a rectangle at a cell is `1` exactly when the column and the row of the
cell lie on the two arcs of the rectangle. -/
theorem RectB.chain_eq_one_iff (r : RectB n) (i j : Fin n) :
    r.chain (i, j) = 1 ↔ InArc r.left r.right i ∧ InArc r.bottom r.top j := by
  unfold RectB.chain
  split_ifs with h <;> simp [h]

/-- The multiplicity of a rectangle at a cell is `0` exactly when the column or the row of the
cell does not lie on the corresponding arc of the rectangle. -/
theorem RectB.chain_eq_zero_iff (r : RectB n) (i j : Fin n) :
    r.chain (i, j) = 0 ↔ ¬ (InArc r.left r.right i ∧ InArc r.bottom r.top j) := by
  unfold RectB.chain
  split_ifs with h <;> simp [h]

namespace EmptyRectB

variable (r : EmptyRectB n) {u₀ v₀ g₀ h₀ : Fin n}

/-- The facts about an empty rectangle and a vertical circle `v` used in the analysis of a block:
the values of the two states on `v` when `v` carries a side, their agreement when it does not,
the side carrying a point of the initial state on the lower or the upper side, and emptiness. -/
private theorem facts (v : Fin n) :
    (v = r.rect.left → r.src v = r.rect.bottom ∧ r.tgt v = r.rect.top) ∧
      (v = r.rect.right → r.src v = r.rect.top ∧ r.tgt v = r.rect.bottom) ∧
      (v ≠ r.rect.left → v ≠ r.rect.right → r.tgt v = r.src v) ∧
      (r.src v = r.rect.bottom → v = r.rect.left) ∧
      (r.src v = r.rect.top → v = r.rect.right) ∧
      (InOpenArc r.rect.left r.rect.right v → ¬ InOpenArc r.rect.bottom r.rect.top (r.src v)) := by
  refine ⟨?_, ?_, r.agree v, ?_, ?_, r.empty v⟩
  · rintro rfl
    exact ⟨r.src_left, r.tgt_left⟩
  · rintro rfl
    exact ⟨r.src_right, r.tgt_right⟩
  · intro h
    exact r.src.injective (h.trans r.src_left.symm)
  · intro h
    exact r.src.injective (h.trans r.src_right.symm)

/-- An empty rectangle that contains neither the north-west nor the south-east cell of a block
does not move the central point of the block into a state: if its final state passes through the
point, so does its initial state. -/
theorem src_apply_eq_of_tgt_apply_eq (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hnw : r.rect.chain (u₀, h₀) = 0) (hse : r.rect.chain (v₀, g₀) = 0) (ht : r.tgt v₀ = h₀) :
    r.src v₀ = h₀ := by
  obtain ⟨f1, f2, f3, -, -, -⟩ := r.facts v₀
  have hl := r.rect.left_ne_right
  have hb := r.rect.bottom_ne_top
  rw [RectB.chain_eq_zero_iff] at hnw hse
  simp only [InArc] at hnw hse
  omega

/-- An empty rectangle that contains neither the north-east nor the south-west cell of a block
does not move the central point of the block out of a state: if its initial state passes through
the point, so does its final state. -/
theorem tgt_apply_eq_of_src_apply_eq (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hne : r.rect.chain (v₀, h₀) = 0) (hsw : r.rect.chain (u₀, g₀) = 0) (hs : r.src v₀ = h₀) :
    r.tgt v₀ = h₀ := by
  obtain ⟨f1, f2, f3, -, -, -⟩ := r.facts v₀
  have hl := r.rect.left_ne_right
  have hb := r.rect.bottom_ne_top
  rw [RectB.chain_eq_zero_iff] at hne hsw
  simp only [InArc] at hne hsw
  omega

/-- An empty rectangle that contains the north-east or the south-west cell of a block, and
neither the north-west nor the south-east cell, has a corner at the central point of the block
through which its initial state passes and its final state does not. -/
theorem src_apply_eq_and_tgt_apply_ne (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hnw : r.rect.chain (u₀, h₀) = 0) (hse : r.rect.chain (v₀, g₀) = 0)
    (h : r.rect.chain (v₀, h₀) = 1 ∨ r.rect.chain (u₀, g₀) = 1) :
    r.src v₀ = h₀ ∧ r.tgt v₀ ≠ h₀ := by
  obtain ⟨f1, f2, -, -, -, -⟩ := r.facts v₀
  have hl := r.rect.left_ne_right
  have hb := r.rect.bottom_ne_top
  rw [RectB.chain_eq_zero_iff] at hnw hse
  rw [RectB.chain_eq_one_iff, RectB.chain_eq_one_iff] at h
  simp only [InArc] at hnw hse h
  omega

/-- An empty rectangle that contains the north-west or the south-east cell of a block, and
neither the north-east nor the south-west cell, has a corner at the central point of the block
through which its final state passes and its initial state does not. -/
theorem tgt_apply_eq_and_src_apply_ne (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hne : r.rect.chain (v₀, h₀) = 0) (hsw : r.rect.chain (u₀, g₀) = 0)
    (h : r.rect.chain (u₀, h₀) = 1 ∨ r.rect.chain (v₀, g₀) = 1) :
    r.tgt v₀ = h₀ ∧ r.src v₀ ≠ h₀ := by
  obtain ⟨f1, f2, -, -, -, -⟩ := r.facts v₀
  have hl := r.rect.left_ne_right
  have hb := r.rect.bottom_ne_top
  rw [RectB.chain_eq_zero_iff] at hne hsw
  rw [RectB.chain_eq_one_iff, RectB.chain_eq_one_iff] at h
  simp only [InArc] at hne hsw h
  omega

/-- The initial state of an empty rectangle that contains exactly one of the north-west and the
south-east cell of a block does not pass through the central point of the block. -/
theorem src_apply_ne_of_chain_add_eq_one (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (h : r.rect.chain (u₀, h₀) + r.rect.chain (v₀, g₀) = 1) : r.src v₀ ≠ h₀ := by
  obtain ⟨f1, f2, -, f4, f5, -⟩ := r.facts v₀
  have hl := r.rect.left_ne_right
  have hb := r.rect.bottom_ne_top
  have h1 : (r.rect.chain (u₀, h₀) = 1 ∧ r.rect.chain (v₀, g₀) = 0) ∨
      (r.rect.chain (u₀, h₀) = 0 ∧ r.rect.chain (v₀, g₀) = 1) := by
    rcases RectB.chain_eq_zero_or_eq_one r.rect (u₀, h₀) with h2 | h2 <;>
      rcases RectB.chain_eq_zero_or_eq_one r.rect (v₀, g₀) with h3 | h3 <;> omega
  rw [RectB.chain_eq_zero_iff, RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff,
    RectB.chain_eq_one_iff] at h1
  simp only [InArc] at h1
  omega

/-- The final state of an empty rectangle that contains exactly one of the north-east and the
south-west cell of a block does not pass through the central point of the block. -/
theorem tgt_apply_ne_of_chain_add_eq_one (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (h : r.rect.chain (v₀, h₀) + r.rect.chain (u₀, g₀) = 1) : r.tgt v₀ ≠ h₀ := by
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := r.facts v₀
  have hl := r.rect.left_ne_right
  have hb := r.rect.bottom_ne_top
  have h1 : (r.rect.chain (v₀, h₀) = 1 ∧ r.rect.chain (u₀, g₀) = 0) ∨
      (r.rect.chain (v₀, h₀) = 0 ∧ r.rect.chain (u₀, g₀) = 1) := by
    rcases RectB.chain_eq_zero_or_eq_one r.rect (v₀, h₀) with h2 | h2 <;>
      rcases RectB.chain_eq_zero_or_eq_one r.rect (u₀, g₀) with h3 | h3 <;> omega
  rw [RectB.chain_eq_zero_iff, RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff,
    RectB.chain_eq_one_iff] at h1
  simp only [InArc] at h1
  omega

/-- Neither state of an empty rectangle that contains the two eastern cells, or the two western
cells, of a block passes through the central point of the block: the point lies inside the
rectangle or inside one of its vertical sides. -/
theorem src_apply_ne_and_tgt_apply_ne (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (h : (r.rect.chain (v₀, h₀) = 1 ∧ r.rect.chain (v₀, g₀) = 1) ∨
      (r.rect.chain (u₀, h₀) = 1 ∧ r.rect.chain (u₀, g₀) = 1)) :
    r.src v₀ ≠ h₀ ∧ r.tgt v₀ ≠ h₀ := by
  obtain ⟨f1, f2, f3, -, -, f6⟩ := r.facts v₀
  have hl := r.rect.left_ne_right
  have hb := r.rect.bottom_ne_top
  simp only [RectB.chain_eq_one_iff] at h
  simp only [InArc, InOpenArc] at h f6
  omega

end EmptyRectB

namespace Diagram

variable (G : Diagram n)

/-! ### The block of a stabilization

From here on `u₀ + 1 = v₀` and `g₀ + 1 = h₀`, and the block of the four cells around the point
`(v₀, h₀)` holds two `X`s of the diagram on one of its diagonals.  The column `p` is one of `u₀`,
`v₀`, with its `X` and its `O` in the rows `g₀`, `h₀`: it is the new column of a stabilization
next to an `X`.  A state passes through the central point when `x v₀ = h₀`. -/

section Block

variable {G} {u₀ v₀ g₀ h₀ p : Fin n} {Z : Finset (Fin n)} {r : EmptyRectB n}

/-! #### `X`s at the north-west and the south-east cell -/

/-- `X`s at the north-west and south-east cells: an empty rectangle without `X` that ends at a
state through the central point starts at a state through the central point. -/
theorem src_apply_eq_of_chainCond_zero (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hNW : G.X u₀ = h₀) (hSE : G.X v₀ = g₀) (h : G.ChainCond Z 0 r.rect.chain)
    (ht : r.tgt v₀ = h₀) : r.src v₀ = h₀ := by
  have h1 : r.rect.chain (u₀, G.X u₀) = 0 := congrFun h.1 u₀
  have h2 : r.rect.chain (v₀, G.X v₀) = 0 := congrFun h.1 v₀
  rw [hNW] at h1
  rw [hSE] at h2
  exact r.src_apply_eq_of_tgt_apply_eq hu hg h1 h2 ht

/-- `X`s at the north-west and south-east cells, the `O` of the column `p` at the north-east or
the south-west cell: an empty rectangle without `X` through that `O` starts at a state through the
central point and ends at a state that does not pass through it. -/
theorem src_apply_eq_and_tgt_apply_ne_of_throughCond_zero (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hNW : G.X u₀ = h₀) (hSE : G.X v₀ = g₀)
    (hp : (p = v₀ ∧ G.O v₀ = h₀) ∨ (p = u₀ ∧ G.O u₀ = g₀))
    (h : G.ThroughCond p 0 r.rect.chain) : r.src v₀ = h₀ ∧ r.tgt v₀ ≠ h₀ := by
  have h1 : r.rect.chain (u₀, G.X u₀) = 0 := congrFun h.1 u₀
  have h2 : r.rect.chain (v₀, G.X v₀) = 0 := congrFun h.1 v₀
  rw [hNW] at h1
  rw [hSE] at h2
  have h3 := h.2
  refine r.src_apply_eq_and_tgt_apply_ne hu hg h1 h2 ?_
  rcases hp with ⟨rfl, hO⟩ | ⟨rfl, hO⟩
  · exact Or.inl (hO ▸ h3)
  · exact Or.inr (hO ▸ h3)

/-- `X`s at the north-west and south-east cells, one of them the `X` of the column `p`: an empty
rectangle whose only `X` is that of the column `p` starts at a state that does not pass through
the central point. -/
theorem src_apply_ne_of_chainCond_single (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hNW : G.X u₀ = h₀) (hSE : G.X v₀ = g₀) (hp : p = u₀ ∨ p = v₀)
    (h : G.ChainCond Z (Pi.single p 1) r.rect.chain) : r.src v₀ ≠ h₀ := by
  have h1 : r.rect.chain (u₀, G.X u₀) = (Pi.single p 1 : Fin n → ℤ) u₀ := congrFun h.1 u₀
  have h2 : r.rect.chain (v₀, G.X v₀) = (Pi.single p 1 : Fin n → ℤ) v₀ := congrFun h.1 v₀
  rw [hNW] at h1
  rw [hSE] at h2
  have huv : u₀ ≠ v₀ := fun e => by rw [e] at hu; omega
  refine r.src_apply_ne_of_chain_add_eq_one hu hg ?_
  rw [h1, h2]
  rcases hp with rfl | rfl
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne huv.symm, add_zero]
  · rw [Pi.single_eq_of_ne huv, Pi.single_eq_same, zero_add]

/-! #### `X`s at the south-west and the north-east cell -/

/-- `X`s at the south-west and north-east cells: an empty rectangle without `X` that starts at a
state through the central point ends at a state through the central point. -/
theorem tgt_apply_eq_of_chainCond_zero (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hSW : G.X u₀ = g₀) (hNE : G.X v₀ = h₀) (h : G.ChainCond Z 0 r.rect.chain)
    (hs : r.src v₀ = h₀) : r.tgt v₀ = h₀ := by
  have h1 : r.rect.chain (u₀, G.X u₀) = 0 := congrFun h.1 u₀
  have h2 : r.rect.chain (v₀, G.X v₀) = 0 := congrFun h.1 v₀
  rw [hSW] at h1
  rw [hNE] at h2
  exact r.tgt_apply_eq_of_src_apply_eq hu hg h2 h1 hs

/-- `X`s at the south-west and north-east cells, the `O` of the column `p` at the north-west or
the south-east cell: an empty rectangle without `X` through that `O` ends at a state through the
central point and starts at a state that does not pass through it. -/
theorem tgt_apply_eq_and_src_apply_ne_of_throughCond_zero (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hSW : G.X u₀ = g₀) (hNE : G.X v₀ = h₀)
    (hp : (p = u₀ ∧ G.O u₀ = h₀) ∨ (p = v₀ ∧ G.O v₀ = g₀))
    (h : G.ThroughCond p 0 r.rect.chain) : r.tgt v₀ = h₀ ∧ r.src v₀ ≠ h₀ := by
  have h1 : r.rect.chain (u₀, G.X u₀) = 0 := congrFun h.1 u₀
  have h2 : r.rect.chain (v₀, G.X v₀) = 0 := congrFun h.1 v₀
  rw [hSW] at h1
  rw [hNE] at h2
  have h3 := h.2
  refine r.tgt_apply_eq_and_src_apply_ne hu hg h2 h1 ?_
  rcases hp with ⟨rfl, hO⟩ | ⟨rfl, hO⟩
  · exact Or.inl (hO ▸ h3)
  · exact Or.inr (hO ▸ h3)

/-- `X`s at the south-west and north-east cells, one of them the `X` of the column `p`: an empty
rectangle whose only `X` is that of the column `p` ends at a state that does not pass through the
central point. -/
theorem tgt_apply_ne_of_chainCond_single (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hSW : G.X u₀ = g₀) (hNE : G.X v₀ = h₀) (hp : p = u₀ ∨ p = v₀)
    (h : G.ChainCond Z (Pi.single p 1) r.rect.chain) : r.tgt v₀ ≠ h₀ := by
  have h1 : r.rect.chain (u₀, G.X u₀) = (Pi.single p 1 : Fin n → ℤ) u₀ := congrFun h.1 u₀
  have h2 : r.rect.chain (v₀, G.X v₀) = (Pi.single p 1 : Fin n → ℤ) v₀ := congrFun h.1 v₀
  rw [hSW] at h1
  rw [hNE] at h2
  have huv : u₀ ≠ v₀ := fun e => by rw [e] at hu; omega
  refine r.tgt_apply_ne_of_chain_add_eq_one hu hg ?_
  rw [h1, h2]
  rcases hp with rfl | rfl
  · rw [Pi.single_eq_of_ne huv.symm, Pi.single_eq_same, zero_add]
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne huv, add_zero]

/-! #### The column with its `X` and its `O` in the block -/

/-- The column `p` of the block has its `X` and its `O` in the two rows of the block: neither
state of an empty rectangle through that `O` whose only `X` is that of the column `p` passes
through the central point. -/
theorem src_apply_ne_and_tgt_apply_ne_of_throughCond_single (hu : (u₀ : ℕ) + 1 = v₀)
    (hg : (g₀ : ℕ) + 1 = h₀) (hp : p = u₀ ∨ p = v₀)
    (hXO : (G.X p = g₀ ∧ G.O p = h₀) ∨ (G.X p = h₀ ∧ G.O p = g₀))
    (h : G.ThroughCond p (Pi.single p 1) r.rect.chain) : r.src v₀ ≠ h₀ ∧ r.tgt v₀ ≠ h₀ := by
  have h1 : r.rect.chain (p, G.X p) = (Pi.single p 1 : Fin n → ℤ) p := congrFun h.1 p
  rw [Pi.single_eq_same] at h1
  have h2 := h.2
  refine r.src_apply_ne_and_tgt_apply_ne hu hg ?_
  rcases hp with rfl | rfl
  · refine Or.inr ?_
    rcases hXO with ⟨hX, hO⟩ | ⟨hX, hO⟩
    · exact ⟨hO ▸ h2, hX ▸ h1⟩
    · exact ⟨hX ▸ h1, hO ▸ h2⟩
  · refine Or.inl ?_
    rcases hXO with ⟨hX, hO⟩ | ⟨hX, hO⟩
    · exact ⟨hO ▸ h2, hX ▸ h1⟩
    · exact ⟨hX ▸ h1, hO ▸ h2⟩

end Block

end Diagram

end Grid
