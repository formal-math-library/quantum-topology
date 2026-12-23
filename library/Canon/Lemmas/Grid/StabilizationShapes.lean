/-
Empty rectangles at a block of four cells, sorted by the cells of the block that they contain,
and the weighted counts of such rectangles.
-/
import Canon.Lemmas.Grid.PointReturn
import Canon.Lemmas.Grid.StabilizationBlock
import Canon.Lemmas.Grid.StabilizationDefs
import Canon.Lemmas.Grid.StabilizationKinds

/-!
# Rectangles at a block, by the cells that they contain

Let `u₀ + 1 = v₀` and `g₀ + 1 = h₀`, so that the four cells `(u₀, h₀)`, `(v₀, h₀)`, `(u₀, g₀)`,
`(v₀, g₀)` (north-west, north-east, south-west, south-east) meet in the point `(v₀, h₀)`.  An
empty rectangle contains none of these cells, one of them, two of them in one row or one column
of the block, or all four; and the cells that it contains decide whether its initial state and
its final state pass through the point:

* no cell: the initial state passes through the point exactly when the final state does;
* the north-east or the south-west cell alone: the initial state does, the final state does
  not;
* the north-west or the south-east cell alone: the final state does, the initial state does
  not;
* two or four cells: neither does.

Hence a weighted count of empty rectangles that contain prescribed cells of the block
(`Grid.Diagram.weightedChainOp`) maps the span of the generators through the point, and the span
of the other generators, into one of these two spans, or vanishes on it.

## Main results

* `Grid.EmptyRectB.chain_eq_zero_of_src_apply_eq`, `Grid.EmptyRectB.chain_eq_zero_of_tgt_apply_eq`:
  the cells that a rectangle cannot contain when one of its states passes through the point.
* `Grid.IsBlockDiagonals.emptyRect`: the list above, with the cells named by the two diagonals
  of the block.
* `Grid.Diagram.weightedChainOp_mem_pointComplement` and the five statements after it: the
  behaviour of a weighted count with prescribed multiplicities at the four cells.
* `Grid.Diagram.BlockOne.stabOp_mem_pointComplement`,
  `Grid.Diagram.BlockTwo.stabOp_mem_pointComplement` and the five statements after each: the same
  for the counts `Grid.Diagram.stabOp` at the block of a stabilization, in its two patterns.
-/

namespace Grid

variable {n : ℕ}

/-- A rectangle that contains two diagonally opposite cells of a block of four cells contains
all four. -/
theorem RectB.chain_eq_one_of_diagonal (r : RectB n) {u₀ v₀ g₀ h₀ : Fin n}
    (h : (r.chain (u₀, h₀) = 1 ∧ r.chain (v₀, g₀) = 1) ∨
      (r.chain (v₀, h₀) = 1 ∧ r.chain (u₀, g₀) = 1)) :
    r.chain (u₀, h₀) = 1 ∧ r.chain (v₀, h₀) = 1 ∧ r.chain (u₀, g₀) = 1 ∧
      r.chain (v₀, g₀) = 1 := by
  simp only [RectB.chain_eq_one_iff] at h ⊢
  tauto

namespace EmptyRectB

variable (r : EmptyRectB n) {u₀ v₀ g₀ h₀ : Fin n}

/-- If the initial state of an empty rectangle passes through the central point of a block, the
rectangle contains neither the north-west nor the south-east cell of the block, and not both
other cells. -/
theorem chain_eq_zero_of_src_apply_eq (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (hs : r.src v₀ = h₀) :
    r.rect.chain (u₀, h₀) = 0 ∧ r.rect.chain (v₀, g₀) = 0 ∧
      ¬ (r.rect.chain (v₀, h₀) = 1 ∧ r.rect.chain (u₀, g₀) = 1) := by
  have h1 := RectB.chain_eq_zero_or_eq_one r.rect (u₀, h₀)
  have h2 := RectB.chain_eq_zero_or_eq_one r.rect (v₀, g₀)
  have h3 : ¬ (r.rect.chain (v₀, h₀) = 1 ∧ r.rect.chain (v₀, g₀) = 1) := fun h =>
    (r.src_apply_ne_and_tgt_apply_ne hu hg (Or.inl h)).1 hs
  have h4 : r.rect.chain (u₀, h₀) + r.rect.chain (v₀, g₀) ≠ 1 := fun h =>
    r.src_apply_ne_of_chain_add_eq_one hu hg h hs
  have h5 : ¬ (r.rect.chain (u₀, h₀) = 1 ∧ r.rect.chain (v₀, g₀) = 1) := fun h =>
    h3 ⟨(r.rect.chain_eq_one_of_diagonal (Or.inl h)).2.1, h.2⟩
  have h6 : ¬ (r.rect.chain (v₀, h₀) = 1 ∧ r.rect.chain (u₀, g₀) = 1) := fun h =>
    h3 ⟨h.1, (r.rect.chain_eq_one_of_diagonal (Or.inr h)).2.2.2⟩
  refine ⟨?_, ?_, h6⟩ <;> omega

/-- If the final state of an empty rectangle passes through the central point of a block, the
rectangle contains neither the north-east nor the south-west cell of the block, and not both
other cells. -/
theorem chain_eq_zero_of_tgt_apply_eq (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀)
    (ht : r.tgt v₀ = h₀) :
    r.rect.chain (v₀, h₀) = 0 ∧ r.rect.chain (u₀, g₀) = 0 ∧
      ¬ (r.rect.chain (u₀, h₀) = 1 ∧ r.rect.chain (v₀, g₀) = 1) := by
  have h1 := RectB.chain_eq_zero_or_eq_one r.rect (v₀, h₀)
  have h2 := RectB.chain_eq_zero_or_eq_one r.rect (u₀, g₀)
  have h3 : ¬ (r.rect.chain (v₀, h₀) = 1 ∧ r.rect.chain (v₀, g₀) = 1) := fun h =>
    (r.src_apply_ne_and_tgt_apply_ne hu hg (Or.inl h)).2 ht
  have h4 : r.rect.chain (v₀, h₀) + r.rect.chain (u₀, g₀) ≠ 1 := fun h =>
    r.tgt_apply_ne_of_chain_add_eq_one hu hg h ht
  have h5 : ¬ (r.rect.chain (v₀, h₀) = 1 ∧ r.rect.chain (u₀, g₀) = 1) := fun h =>
    h3 ⟨h.1, (r.rect.chain_eq_one_of_diagonal (Or.inr h)).2.2.2⟩
  have h6 : ¬ (r.rect.chain (u₀, h₀) = 1 ∧ r.rect.chain (v₀, g₀) = 1) := fun h =>
    h3 ⟨(r.rect.chain_eq_one_of_diagonal (Or.inl h)).2.1, h.2⟩
  refine ⟨?_, ?_, h6⟩ <;> omega

end EmptyRectB

namespace Diagram

variable (G : Diagram n) {k : Type*} [CommRing k]

/-- If no empty rectangle counted by a weighted count starts at a state of `A`, then the count
vanishes on the combinations of generators with state in `A`. -/
theorem weightedChainOp_eq_zero_of_supported (B : Finset (Fin n)) (w : EmptyRectB n → k)
    (cond : RectB n → Prop) [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ)
    {A : Set (Equiv.Perm (Fin n))} (h : ∀ r : EmptyRectB n, cond r.rect → r.src ∉ A)
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ A}) :
    G.weightedChainOp k B w cond ch z = 0 := by
  unfold weightedChainOp
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  beta_reduce
  rw [Finset.sum_eq_zero, smul_zero]
  intro r hr
  have hsrc : r.src = g.1 := (Finset.mem_filter.1 hr).2
  rw [if_neg]
  exact fun hcond => h r hcond (hsrc ▸ hz hg)

end Diagram

/-! ### The cells of a block by their diagonals -/

/-- The cells `a₁`, `a₂` are the north-east and the south-west cell, in one of the two orders,
and the cells `b₁`, `b₂` the north-west and the south-east cell, in one of the two orders, of
the block of four cells around the point `(v₀, h₀)`, where `u₀ + 1 = v₀` and `g₀ + 1 = h₀`. -/
def IsBlockDiagonals (u₀ v₀ g₀ h₀ : Fin n) (a₁ a₂ b₁ b₂ : Fin n × Fin n) : Prop :=
  (u₀ : ℕ) + 1 = v₀ ∧ (g₀ : ℕ) + 1 = h₀ ∧
    ((a₁ = (v₀, h₀) ∧ a₂ = (u₀, g₀)) ∨ (a₁ = (u₀, g₀) ∧ a₂ = (v₀, h₀))) ∧
    ((b₁ = (u₀, h₀) ∧ b₂ = (v₀, g₀)) ∨ (b₁ = (v₀, g₀) ∧ b₂ = (u₀, h₀)))

/-- What the cells of a block contained in an empty rectangle say about the two states of the
rectangle and the central point `(v₀, h₀)` of the block, the cells being named by the two
diagonals of the block. -/
theorem IsBlockDiagonals.emptyRect {u₀ v₀ g₀ h₀ : Fin n} {a₁ a₂ b₁ b₂ : Fin n × Fin n}
    (hD : IsBlockDiagonals u₀ v₀ g₀ h₀ a₁ a₂ b₁ b₂) (r : EmptyRectB n) :
    (r.src v₀ = h₀ → r.rect.chain b₁ = 0 ∧ r.rect.chain b₂ = 0 ∧
        ¬ (r.rect.chain a₁ = 1 ∧ r.rect.chain a₂ = 1)) ∧
      (r.tgt v₀ = h₀ → r.rect.chain a₁ = 0 ∧ r.rect.chain a₂ = 0 ∧
        ¬ (r.rect.chain b₁ = 1 ∧ r.rect.chain b₂ = 1)) ∧
      (r.rect.chain b₁ = 0 → r.rect.chain b₂ = 0 →
        (r.rect.chain a₁ = 1 ∨ r.rect.chain a₂ = 1) → r.src v₀ = h₀ ∧ r.tgt v₀ ≠ h₀) ∧
      (r.rect.chain a₁ = 0 → r.rect.chain a₂ = 0 →
        (r.rect.chain b₁ = 1 ∨ r.rect.chain b₂ = 1) → r.tgt v₀ = h₀ ∧ r.src v₀ ≠ h₀) ∧
      (r.rect.chain b₁ = 0 → r.rect.chain b₂ = 0 → r.tgt v₀ = h₀ → r.src v₀ = h₀) ∧
      (r.rect.chain a₁ = 0 → r.rect.chain a₂ = 0 → r.src v₀ = h₀ → r.tgt v₀ = h₀) := by
  obtain ⟨hu, hg, ha, hb⟩ := hD
  refine ⟨fun hs => ?_, fun ht => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 ht => ?_,
    fun h1 h2 hs => ?_⟩
  · have f := r.chain_eq_zero_of_src_apply_eq hu hg hs
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · have f := r.chain_eq_zero_of_tgt_apply_eq hu hg ht
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · have f := r.src_apply_eq_and_tgt_apply_ne hu hg
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · have f := r.tgt_apply_eq_and_src_apply_ne hu hg
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · have f := fun h h' => r.src_apply_eq_of_tgt_apply_eq hu hg h h' ht
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · have f := fun h h' => r.tgt_apply_eq_of_src_apply_eq hu hg h h' hs
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

namespace Diagram

variable {k : Type*} [CommRing k]

section Diagonals

variable (G : Diagram n) {u₀ v₀ g₀ h₀ : Fin n} {a₁ a₂ b₁ b₂ : Fin n × Fin n}
  (B : Finset (Fin n)) (w : EmptyRectB n → k) (cond : RectB n → Prop) [DecidablePred cond]
  (ch : RectB n → Fin n × Fin n → ℤ) {α₁ α₂ β₁ β₂ : ℤ}
  {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}

/-- A weighted count of empty rectangles with prescribed multiplicities at the cells of a
block takes its values in the span of the generators off the central point, if a cell of the
first diagonal or both cells of the second diagonal are prescribed to lie in the rectangles. -/
theorem weightedChainOp_mem_pointComplement (hD : IsBlockDiagonals u₀ v₀ g₀ h₀ a₁ a₂ b₁ b₂)
    (hcond : ∀ r, cond r → r.chain a₁ = α₁ ∧ r.chain a₂ = α₂ ∧ r.chain b₁ = β₁ ∧ r.chain b₂ = β₂)
    (hp : α₁ ≠ 0 ∨ α₂ ≠ 0 ∨ (β₁ = 1 ∧ β₂ = 1))
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G.weightedChainOp k B w cond ch z ∈ pointComplement k v₀ h₀ :=
  G.weightedChainOp_mem_supported B w cond ch (A := Set.univ) (A' := {x | x v₀ ≠ h₀})
    (fun r hr _ ht => by
      obtain ⟨h1, h2, h3, h4⟩ := hcond _ hr
      have := (hD.emptyRect r).2.1 ht
      rw [h1, h2, h3, h4] at this
      tauto)
    (fun _ _ => Set.mem_univ _)

/-- A weighted count of empty rectangles with prescribed multiplicities at the cells of a
block takes its values in the span of the generators through the central point, if exactly one
cell of the second diagonal and no cell of the first is prescribed to lie in the rectangles. -/
theorem weightedChainOp_mem_pointSubmodule (hD : IsBlockDiagonals u₀ v₀ g₀ h₀ a₁ a₂ b₁ b₂)
    (hcond : ∀ r, cond r → r.chain a₁ = α₁ ∧ r.chain a₂ = α₂ ∧ r.chain b₁ = β₁ ∧ r.chain b₂ = β₂)
    (hp : α₁ = 0 ∧ α₂ = 0 ∧ (β₁ = 1 ∨ β₂ = 1))
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G.weightedChainOp k B w cond ch z ∈ pointSubmodule k v₀ h₀ :=
  G.weightedChainOp_mem_supported B w cond ch (A := Set.univ) (A' := {x | x v₀ = h₀})
    (fun r hr _ => by
      obtain ⟨h1, h2, h3, h4⟩ := hcond _ hr
      have := (hD.emptyRect r).2.2.2.1
      rw [h1, h2, h3, h4] at this
      exact (this hp.1 hp.2.1 hp.2.2).1)
    (fun _ _ => Set.mem_univ _)

/-- A weighted count of empty rectangles with prescribed multiplicities at the cells of a
block vanishes on the span of the generators through the central point, if a cell of the second
diagonal or both cells of the first diagonal are prescribed to lie in the rectangles. -/
theorem weightedChainOp_eq_zero_of_mem_pointSubmodule
    (hD : IsBlockDiagonals u₀ v₀ g₀ h₀ a₁ a₂ b₁ b₂)
    (hcond : ∀ r, cond r → r.chain a₁ = α₁ ∧ r.chain a₂ = α₂ ∧ r.chain b₁ = β₁ ∧ r.chain b₂ = β₂)
    (hp : β₁ ≠ 0 ∨ β₂ ≠ 0 ∨ (α₁ = 1 ∧ α₂ = 1)) (hz : z ∈ pointSubmodule k v₀ h₀) :
    G.weightedChainOp k B w cond ch z = 0 :=
  G.weightedChainOp_eq_zero_of_supported B w cond ch (A := {x | x v₀ = h₀})
    (fun r hr hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hcond _ hr
      have := (hD.emptyRect r).1 hs
      rw [h1, h2, h3, h4] at this
      tauto) hz

/-- A weighted count of empty rectangles with prescribed multiplicities at the cells of a
block vanishes on the span of the generators off the central point, if exactly one cell of the
first diagonal and no cell of the second is prescribed to lie in the rectangles. -/
theorem weightedChainOp_eq_zero_of_mem_pointComplement
    (hD : IsBlockDiagonals u₀ v₀ g₀ h₀ a₁ a₂ b₁ b₂)
    (hcond : ∀ r, cond r → r.chain a₁ = α₁ ∧ r.chain a₂ = α₂ ∧ r.chain b₁ = β₁ ∧ r.chain b₂ = β₂)
    (hp : β₁ = 0 ∧ β₂ = 0 ∧ (α₁ = 1 ∨ α₂ = 1)) (hz : z ∈ pointComplement k v₀ h₀) :
    G.weightedChainOp k B w cond ch z = 0 :=
  G.weightedChainOp_eq_zero_of_supported B w cond ch (A := {x | x v₀ ≠ h₀})
    (fun r hr hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hcond _ hr
      have := (hD.emptyRect r).2.2.1
      rw [h1, h2, h3, h4] at this
      exact hs (this hp.1 hp.2.1 hp.2.2).1) hz

/-- A weighted count of empty rectangles that are prescribed to contain no cell of the first
diagonal of a block maps the span of the generators through the central point to itself. -/
theorem weightedChainOp_mem_pointSubmodule_of_mem
    (hD : IsBlockDiagonals u₀ v₀ g₀ h₀ a₁ a₂ b₁ b₂)
    (hcond : ∀ r, cond r → r.chain a₁ = 0 ∧ r.chain a₂ = 0) (hz : z ∈ pointSubmodule k v₀ h₀) :
    G.weightedChainOp k B w cond ch z ∈ pointSubmodule k v₀ h₀ :=
  G.weightedChainOp_mem_supported B w cond ch (A := {x | x v₀ = h₀}) (A' := {x | x v₀ = h₀})
    (fun r hr hs => (hD.emptyRect r).2.2.2.2.2 (hcond _ hr).1 (hcond _ hr).2 hs) hz

/-- A weighted count of empty rectangles that are prescribed to contain no cell of the second
diagonal of a block maps the span of the generators off the central point to itself. -/
theorem weightedChainOp_mem_pointComplement_of_mem
    (hD : IsBlockDiagonals u₀ v₀ g₀ h₀ a₁ a₂ b₁ b₂)
    (hcond : ∀ r, cond r → r.chain b₁ = 0 ∧ r.chain b₂ = 0) (hz : z ∈ pointComplement k v₀ h₀) :
    G.weightedChainOp k B w cond ch z ∈ pointComplement k v₀ h₀ :=
  G.weightedChainOp_mem_supported B w cond ch (A := {x | x v₀ ≠ h₀}) (A' := {x | x v₀ ≠ h₀})
    (fun r hr hs ht => hs ((hD.emptyRect r).2.2.2.2.1 (hcond _ hr).1 (hcond _ hr).2 ht)) hz

end Diagonals

/-! ### The two patterns of the block of a stabilization -/

section Patterns

variable {G' : Diagram (n + 1)} {p : Fin (n + 1)} {c j : Fin n}

/-- In a block of the first pattern, the cell of the `O` of the new column `p` and the cell
without decoration form the diagonal from the south-west to the north-east, and the cells of
the two `X`s the other diagonal; here the cells are named by the columns `p` and
`p.succAbove c` of the block and the rows of the `O` and the `X` of `p`. -/
theorem BlockOne.isBlockDiagonals (hB : G'.BlockOne p c j) :
    IsBlockDiagonals c.castSucc c.succ j.castSucc j.succ (p, G'.O p) (p.succAbove c, G'.X p)
      (p, G'.X p) (p.succAbove c, G'.O p) := by
  obtain ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := hB
  · have h5 : G'.X p = j.castSucc := by rw [h3, h2]
    have h6 : p.succAbove c = c.castSucc := by rw [h3, Fin.succAbove_succ_self]
    rw [h4, h5, h6, h3]
    exact ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · have h5 : G'.X p = j.succ := by rw [h3, h1]
    have h6 : p.succAbove c = c.succ := by rw [h3, Fin.succAbove_castSucc_self]
    rw [h4, h5, h6, h3]
    exact ⟨by simp, by simp, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- In a block of the second pattern, the cells of the two `X`s form the diagonal from the
south-west to the north-east, and the cell of the `O` of the new column `p` and the cell
without decoration the other diagonal; here the cells are named by the columns `p` and
`p.succAbove c` of the block and the rows of the `O` and the `X` of `p`. -/
theorem BlockTwo.isBlockDiagonals (hB : G'.BlockTwo p c j) :
    IsBlockDiagonals c.castSucc c.succ j.castSucc j.succ (p, G'.X p) (p.succAbove c, G'.O p)
      (p, G'.O p) (p.succAbove c, G'.X p) := by
  obtain ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := hB
  · have h5 : G'.X p = j.castSucc := by rw [h3, h1]
    have h6 : p.succAbove c = c.succ := by rw [h3, Fin.succAbove_castSucc_self]
    rw [h4, h5, h6, h3]
    exact ⟨by simp, by simp, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  · have h5 : G'.X p = j.succ := by rw [h3, h2]
    have h6 : p.succAbove c = c.castSucc := by rw [h3, Fin.succAbove_succ_self]
    rw [h4, h5, h6, h3]
    exact ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- In a block of the first pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration takes its values in the span of the generators off the
central point, if `o ≠ 0` or `e ≠ 0` or `xp = xq = 1`. -/
theorem BlockOne.stabOp_mem_pointComplement (hB : G'.BlockOne p c j) (S : EmptyRectB (n + 1) → ℤˣ)
    {o xp xq e : ℤ} (ha : o ≠ 0 ∨ e ≠ 0 ∨ (xp = 1 ∧ xq = 1))
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z ∈ pointComplement k c.succ j.succ :=
  G'.weightedChainOp_mem_pointComplement _ _ _ _ hB.isBlockDiagonals
    (α₁ := o) (α₂ := e) (β₁ := xp) (β₂ := xq)
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      tauto) ha z

/-- In a block of the first pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration takes its values in the span of the generators through the
central point, if `o = e = 0` and one of `xp`, `xq` is `1`. -/
theorem BlockOne.stabOp_mem_pointSubmodule (hB : G'.BlockOne p c j) (S : EmptyRectB (n + 1) → ℤˣ)
    {o xp xq e : ℤ} (ha : o = 0 ∧ e = 0 ∧ (xp = 1 ∨ xq = 1))
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z ∈ pointSubmodule k c.succ j.succ :=
  G'.weightedChainOp_mem_pointSubmodule _ _ _ _ hB.isBlockDiagonals
    (α₁ := o) (α₂ := e) (β₁ := xp) (β₂ := xq)
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      tauto) ha z

/-- In a block of the first pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration vanishes on the span of the generators through the central
point, if `xp ≠ 0` or `xq ≠ 0` or `o = e = 1`. -/
theorem BlockOne.stabOp_eq_zero_of_mem_pointSubmodule (hB : G'.BlockOne p c j)
    (S : EmptyRectB (n + 1) → ℤˣ) {o xp xq e : ℤ}
    (ha : xp ≠ 0 ∨ xq ≠ 0 ∨ (o = 1 ∧ e = 1))
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ pointSubmodule k c.succ j.succ) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z = 0 :=
  G'.weightedChainOp_eq_zero_of_mem_pointSubmodule _ _ _ _ hB.isBlockDiagonals
    (α₁ := o) (α₂ := e) (β₁ := xp) (β₂ := xq)
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      tauto) ha hz

/-- In a block of the first pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration vanishes on the span of the generators off the central
point, if `xp = xq = 0` and one of `o`, `e` is `1`. -/
theorem BlockOne.stabOp_eq_zero_of_mem_pointComplement (hB : G'.BlockOne p c j)
    (S : EmptyRectB (n + 1) → ℤˣ) {o xp xq e : ℤ}
    (ha : xp = 0 ∧ xq = 0 ∧ (o = 1 ∨ e = 1))
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ pointComplement k c.succ j.succ) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z = 0 :=
  G'.weightedChainOp_eq_zero_of_mem_pointComplement _ _ _ _ hB.isBlockDiagonals
    (α₁ := o) (α₂ := e) (β₁ := xp) (β₂ := xq)
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      tauto) ha hz

/-- In a block of the first pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration maps the span of the generators through the central point
to itself, if `o = e = 0`. -/
theorem BlockOne.stabOp_mem_pointSubmodule_of_mem (hB : G'.BlockOne p c j)
    (S : EmptyRectB (n + 1) → ℤˣ) {o xp xq e : ℤ} (ha : o = 0 ∧ e = 0)
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ pointSubmodule k c.succ j.succ) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z ∈ pointSubmodule k c.succ j.succ :=
  G'.weightedChainOp_mem_pointSubmodule_of_mem _ _ _ _ hB.isBlockDiagonals
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      obtain ⟨h1, h2⟩ := ha
      subst h1 h2
      tauto) hz

/-- In a block of the first pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration maps the span of the generators off the central point to
itself, if `xp = xq = 0`. -/
theorem BlockOne.stabOp_mem_pointComplement_of_mem (hB : G'.BlockOne p c j)
    (S : EmptyRectB (n + 1) → ℤˣ) {o xp xq e : ℤ} (ha : xp = 0 ∧ xq = 0)
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ pointComplement k c.succ j.succ) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z ∈ pointComplement k c.succ j.succ :=
  G'.weightedChainOp_mem_pointComplement_of_mem _ _ _ _ hB.isBlockDiagonals
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      obtain ⟨h1, h2⟩ := ha
      subst h1 h2
      tauto) hz

/-- In a block of the second pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration takes its values in the span of the generators off the
central point, if `xp ≠ 0` or `xq ≠ 0` or `o = e = 1`. -/
theorem BlockTwo.stabOp_mem_pointComplement (hB : G'.BlockTwo p c j) (S : EmptyRectB (n + 1) → ℤˣ)
    {o xp xq e : ℤ} (ha : xp ≠ 0 ∨ xq ≠ 0 ∨ (o = 1 ∧ e = 1))
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z ∈ pointComplement k c.succ j.succ :=
  G'.weightedChainOp_mem_pointComplement _ _ _ _ hB.isBlockDiagonals
    (α₁ := xp) (α₂ := xq) (β₁ := o) (β₂ := e)
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      tauto) ha z

/-- In a block of the second pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration takes its values in the span of the generators through the
central point, if `xp = xq = 0` and one of `o`, `e` is `1`. -/
theorem BlockTwo.stabOp_mem_pointSubmodule (hB : G'.BlockTwo p c j) (S : EmptyRectB (n + 1) → ℤˣ)
    {o xp xq e : ℤ} (ha : xp = 0 ∧ xq = 0 ∧ (o = 1 ∨ e = 1))
    (z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z ∈ pointSubmodule k c.succ j.succ :=
  G'.weightedChainOp_mem_pointSubmodule _ _ _ _ hB.isBlockDiagonals
    (α₁ := xp) (α₂ := xq) (β₁ := o) (β₂ := e)
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      tauto) ha z

/-- In a block of the second pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration vanishes on the span of the generators through the central
point, if `o ≠ 0` or `e ≠ 0` or `xp = xq = 1`. -/
theorem BlockTwo.stabOp_eq_zero_of_mem_pointSubmodule (hB : G'.BlockTwo p c j)
    (S : EmptyRectB (n + 1) → ℤˣ) {o xp xq e : ℤ}
    (ha : o ≠ 0 ∨ e ≠ 0 ∨ (xp = 1 ∧ xq = 1))
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ pointSubmodule k c.succ j.succ) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z = 0 :=
  G'.weightedChainOp_eq_zero_of_mem_pointSubmodule _ _ _ _ hB.isBlockDiagonals
    (α₁ := xp) (α₂ := xq) (β₁ := o) (β₂ := e)
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      tauto) ha hz

/-- In a block of the second pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration vanishes on the span of the generators off the central
point, if `o = e = 0` and one of `xp`, `xq` is `1`. -/
theorem BlockTwo.stabOp_eq_zero_of_mem_pointComplement (hB : G'.BlockTwo p c j)
    (S : EmptyRectB (n + 1) → ℤˣ) {o xp xq e : ℤ}
    (ha : o = 0 ∧ e = 0 ∧ (xp = 1 ∨ xq = 1))
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ pointComplement k c.succ j.succ) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z = 0 :=
  G'.weightedChainOp_eq_zero_of_mem_pointComplement _ _ _ _ hB.isBlockDiagonals
    (α₁ := xp) (α₂ := xq) (β₁ := o) (β₂ := e)
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      tauto) ha hz

/-- In a block of the second pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration maps the span of the generators through the central point
to itself, if `xp = xq = 0`. -/
theorem BlockTwo.stabOp_mem_pointSubmodule_of_mem (hB : G'.BlockTwo p c j)
    (S : EmptyRectB (n + 1) → ℤˣ) {o xp xq e : ℤ} (ha : xp = 0 ∧ xq = 0)
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ pointSubmodule k c.succ j.succ) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z ∈ pointSubmodule k c.succ j.succ :=
  G'.weightedChainOp_mem_pointSubmodule_of_mem _ _ _ _ hB.isBlockDiagonals
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      obtain ⟨h1, h2⟩ := ha
      subst h1 h2
      tauto) hz

/-- In a block of the second pattern, the count of the empty rectangles with the multiplicities
`(o, xp, xq, e)` at the `O` of the new column `p`, at its `X`, at the other `X` of the block and at
the cell of the block without decoration maps the span of the generators off the central point to
itself, if `o = e = 0`. -/
theorem BlockTwo.stabOp_mem_pointComplement_of_mem (hB : G'.BlockTwo p c j)
    (S : EmptyRectB (n + 1) → ℤˣ) {o xp xq e : ℤ} (ha : o = 0 ∧ e = 0)
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ pointComplement k c.succ j.succ) :
    G'.stabOp k S p (p.succAbove c) (o, xp, xq, e) z ∈ pointComplement k c.succ j.succ :=
  G'.weightedChainOp_mem_pointComplement_of_mem _ _ _ _ hB.isBlockDiagonals
    (fun r hr => by
      simp only [kindOf, Prod.mk.injEq] at hr
      obtain ⟨h1, h2⟩ := ha
      subst h1 h2
      tauto) hz

end Patterns

end Diagram

end Grid
