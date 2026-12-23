/-
The rectangles around a point of a grid state: the half-turn, and counting operators.
-/
import Canon.Lemmas.Grid.PointRectangles
import Canon.Lemmas.Grid.WeightedChainOp

/-!
# No return to a point: the half-turn and the counting operators

`Canon.Lemmas.Grid.PointRectangles` shows that a grid state left by the empty rectangle whose
upper right corner is a point `(β, α)` of the state does not come back to that point, by a
rectangle with the point as its upper left corner, after at least one round of two rectangles
with the point inside their left and their right side and a rectangle with the point inside its
lower side.  Here the same is shown for the configuration turned by a half-turn, and both
statements are given for the operators counting empty rectangles.

## Main definitions and results

* `Grid.halfTurn`, `Grid.EmptyRectB.halfTurn`: the half-turn of the grid on grid states and on
  empty rectangles.
* `Grid.emptyAt_three_iff'`, `Grid.colChain_three'`: the rectangles through the point as
  juxtapositions of three rectangles, in the turned configuration.
* `Grid.Diagram.weightedChainOp_mem_supported`: a counting operator maps the generators with
  states in a set `A` into the span of the generators with states in `A'` when the counted
  rectangles lead from `A` to `A'`.
* `Grid.Diagram.weightedChainOp_return_eq_zero`: the composite of the operators counting the five
  kinds of rectangles, with at least one round, is zero; and
  `Grid.Diagram.weightedChainOp_return_eq_zero'` for the configuration turned by a half-turn.
-/

namespace Grid

variable {n : ℕ}

/-! ### The half-turn -/

/-- The half-turn of a circle reverses the cyclic intervals. -/
theorem inOpenArc_rev {a b i : Fin n} : InOpenArc b.rev a.rev i.rev ↔ InOpenArc a b i := by
  simp only [InOpenArc, Fin.lt_def, Fin.val_rev]
  omega

/-- The grid state turned by a half-turn of the grid: its points are the `(rev i, rev (x i))`
for the points `(i, x i)` of `x`. -/
def halfTurn (x : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * x * Fin.revPerm

/-- The points of the turned state. -/
theorem halfTurn_apply_rev (x : Equiv.Perm (Fin n)) (i : Fin n) :
    halfTurn x i.rev = (x i).rev := by
  simp [halfTurn]

/-- The half-turn of a state with two points exchanged. -/
theorem halfTurn_mul_swap (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    halfTurn (x * Equiv.swap a b) = halfTurn x * Equiv.swap a.rev b.rev := by
  refine Equiv.ext fun i => ?_
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  rcases eq_or_ne i a with rfl | ha
  · rw [halfTurn_apply_rev, mul_swap_apply_left, mul_swap_apply_left, halfTurn_apply_rev]
  rcases eq_or_ne i b with rfl | hb
  · rw [halfTurn_apply_rev, mul_swap_apply_right, mul_swap_apply_right, halfTurn_apply_rev]
  · rw [halfTurn_apply_rev, mul_swap_apply_of_ne x ha hb,
      mul_swap_apply_of_ne _ (fun h => ha (Fin.rev_injective h))
        (fun h => hb (Fin.rev_injective h)), halfTurn_apply_rev]

/-- A rectangle of the turned state is empty exactly when the rectangle of the state is. -/
theorem emptyAt_halfTurn {x : Equiv.Perm (Fin n)} {a b : Fin n} :
    EmptyAt (halfTurn x) b.rev a.rev ↔ EmptyAt x a b := by
  unfold EmptyAt
  rw [Fin.rev_surjective.forall]
  simp only [halfTurn_apply_rev, inOpenArc_rev]

namespace EmptyRectB

/-- The empty rectangle turned by a half-turn of the grid. -/
def halfTurn (r : EmptyRectB n) : EmptyRectB n :=
  ofCols (Grid.halfTurn r.src) r.rect.right.rev r.rect.left.rev
    (fun h => r.rect.left_ne_right (Fin.rev_injective h).symm) (emptyAt_halfTurn.2 r.emptyAt)

/-- The initial state of the turned rectangle. -/
theorem halfTurn_src (r : EmptyRectB n) : r.halfTurn.src = Grid.halfTurn r.src := rfl

/-- The left side of the turned rectangle. -/
theorem halfTurn_left (r : EmptyRectB n) : r.halfTurn.rect.left = r.rect.right.rev := rfl

/-- The right side of the turned rectangle. -/
theorem halfTurn_right (r : EmptyRectB n) : r.halfTurn.rect.right = r.rect.left.rev := rfl

/-- The lower side of the turned rectangle. -/
theorem halfTurn_bottom (r : EmptyRectB n) : r.halfTurn.rect.bottom = r.rect.top.rev := by
  rw [bottom_eq, halfTurn_src, halfTurn_left, halfTurn_apply_rev, ← top_eq]

/-- The upper side of the turned rectangle. -/
theorem halfTurn_top (r : EmptyRectB n) : r.halfTurn.rect.top = r.rect.bottom.rev := by
  rw [top_eq, halfTurn_src, halfTurn_right, halfTurn_apply_rev, ← bottom_eq]

/-- The final state of the turned rectangle. -/
theorem halfTurn_tgt (r : EmptyRectB n) : r.halfTurn.tgt = Grid.halfTurn r.tgt := by
  rw [tgt_eq, halfTurn_src, halfTurn_left, halfTurn_right, r.tgt_eq, halfTurn_mul_swap,
    Equiv.swap_comm]

variable {β α : Fin n}

/-- The configuration of `Grid.EmptyRectB.isBlockedAt_tgt_of_three` turned by a half-turn: a
rectangle whose lower left corner is the point `(β, α)`, followed by a rectangle with the point
inside its right side and by a rectangle with the point inside its left side, ends at a state
whose half-turn is blocked. -/
theorem isBlockedAt_halfTurn_tgt_of_three {r₀ r₁ r₂ : EmptyRectB n} (h₀₁ : r₀.tgt = r₁.src)
    (h₁₂ : r₁.tgt = r₂.src) (k₀ : r₀.rect.left = β ∧ r₀.rect.bottom = α)
    (k₁ : r₁.rect.right = β ∧ InOpenArc r₁.rect.bottom r₁.rect.top α)
    (k₂ : r₂.rect.left = β ∧ InOpenArc r₂.rect.bottom r₂.rect.top α) :
    IsBlockedAt β.rev α.rev (Grid.halfTurn r₂.tgt) := by
  rw [← halfTurn_tgt]
  refine isBlockedAt_tgt_of_three (r₀ := r₀.halfTurn) (r₁ := r₁.halfTurn) ?_ ?_ ?_ ?_ ?_
  · rw [halfTurn_tgt, halfTurn_src, h₀₁]
  · rw [halfTurn_tgt, halfTurn_src, h₁₂]
  · rw [halfTurn_right, halfTurn_top, k₀.1, k₀.2]
    exact ⟨rfl, rfl⟩
  · rw [halfTurn_left, halfTurn_bottom, halfTurn_top, k₁.1]
    exact ⟨rfl, inOpenArc_rev.2 k₁.2⟩
  · rw [halfTurn_right, halfTurn_bottom, halfTurn_top, k₂.1]
    exact ⟨rfl, inOpenArc_rev.2 k₂.2⟩

/-- The configuration of `Grid.EmptyRectB.isBlockedAt_tgt` turned by a half-turn. -/
theorem isBlockedAt_halfTurn_tgt {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src)
    (hZ : IsBlockedAt β.rev α.rev (Grid.halfTurn r₁.src))
    (k₁ : r₁.rect.right = β ∧ InOpenArc r₁.rect.bottom r₁.rect.top α)
    (k₂ : r₂.rect.left = β ∧ InOpenArc r₂.rect.bottom r₂.rect.top α) :
    IsBlockedAt β.rev α.rev (Grid.halfTurn r₂.tgt) := by
  rw [← halfTurn_tgt]
  refine isBlockedAt_tgt (r₁ := r₁.halfTurn) ?_ hZ ?_ ?_
  · rw [halfTurn_tgt, halfTurn_src, h]
  · rw [halfTurn_left, halfTurn_bottom, halfTurn_top, k₁.1]
    exact ⟨rfl, inOpenArc_rev.2 k₁.2⟩
  · rw [halfTurn_right, halfTurn_bottom, halfTurn_top, k₂.1]
    exact ⟨rfl, inOpenArc_rev.2 k₂.2⟩

/-- The configuration of `Grid.EmptyRectB.not_isBlockedAt_src` turned by a half-turn: a rectangle
with the point `(β, α)` inside its upper side that is followed by a rectangle whose lower right
corner is the point does not start at a state whose half-turn is blocked. -/
theorem not_isBlockedAt_halfTurn_src {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src)
    (k₁ : r₁.rect.top = α ∧ InOpenArc r₁.rect.left r₁.rect.right β)
    (k₂ : r₂.rect.right = β ∧ r₂.rect.bottom = α) :
    ¬ IsBlockedAt β.rev α.rev (Grid.halfTurn r₁.src) := by
  rw [← halfTurn_src]
  refine not_isBlockedAt_src (r₂ := r₂.halfTurn) ?_ ?_ ?_
  · rw [halfTurn_tgt, halfTurn_src, h]
  · rw [halfTurn_bottom, halfTurn_left, halfTurn_right, k₁.1]
    exact ⟨rfl, inOpenArc_rev.2 k₁.2⟩
  · rw [halfTurn_left, halfTurn_top, k₂.1, k₂.2]
    exact ⟨rfl, rfl⟩

end EmptyRectB

/-! ### The three rectangles through the point, turned by a half-turn -/

section Three

variable {β α : Fin n} {x : Equiv.Perm (Fin n)} {c r : Fin n}

/-- `Grid.emptyAt_three_iff` turned by a half-turn: a rectangle leaving the point `(β, α)`, its
lower left corner, a rectangle with the point inside its upper side and a rectangle returning to
the point, its lower right corner, are empty, one after the other, exactly when the rectangle
with the same left and right sides as the second one, which contains the point in its interior,
contains no other point of the state. -/
theorem emptyAt_three_iff' (hx : x β = α) (hcβ : c ≠ β) (hrβ : r ≠ β) :
    (EmptyAt x β c ∧ InOpenArc r c β ∧ EmptyAt (x * Equiv.swap β c) r c ∧
        EmptyAt (x * Equiv.swap β c * Equiv.swap r c) r β) ↔
      InOpenArc r c β ∧ InOpenArc (x r) (x c) α ∧
        ∀ i, InOpenArc r c i → i ≠ β → ¬ InOpenArc (x r) (x c) (x i) := by
  have h := emptyAt_three_iff (x := halfTurn x) (β := β.rev) (α := α.rev) (c := c.rev)
    (r := r.rev) (by rw [halfTurn_apply_rev, hx]) (fun h => hcβ (Fin.rev_injective h))
    (fun h => hrβ (Fin.rev_injective h))
  have e₁ : EmptyAt (halfTurn x * Equiv.swap c.rev β.rev) c.rev r.rev ↔
      EmptyAt (x * Equiv.swap β c) r c := by
    rw [← halfTurn_mul_swap, emptyAt_halfTurn, Equiv.swap_comm]
  have e₂ : EmptyAt (halfTurn x * Equiv.swap c.rev β.rev * Equiv.swap c.rev r.rev) β.rev r.rev ↔
      EmptyAt (x * Equiv.swap β c * Equiv.swap r c) r β := by
    rw [← halfTurn_mul_swap, ← halfTurn_mul_swap, emptyAt_halfTurn, Equiv.swap_comm c β,
      Equiv.swap_comm c r]
  have e₃ : (∀ i, InOpenArc c.rev r.rev i → i ≠ β.rev →
      ¬ InOpenArc (halfTurn x c.rev) (halfTurn x r.rev) (halfTurn x i)) ↔
      ∀ i, InOpenArc r c i → i ≠ β → ¬ InOpenArc (x r) (x c) (x i) := by
    rw [Fin.rev_surjective.forall]
    simp only [halfTurn_apply_rev, inOpenArc_rev, ne_eq, Fin.rev_inj]
  rw [emptyAt_halfTurn, e₁, e₂, e₃, inOpenArc_rev, halfTurn_apply_rev, halfTurn_apply_rev,
    inOpenArc_rev] at h
  exact h

/-- `Grid.colChain_three` turned by a half-turn: the 2-chains of the three rectangles add up to
the 2-chain of the rectangle through the point. -/
theorem colChain_three' (hx : x β = α) (hcβ : c ≠ β) (hrβ : r ≠ β) (hβ : InOpenArc r c β)
    (hα : InOpenArc (x r) (x c) α) (i j : Fin n) :
    colChain x β c i j + colChain (x * Equiv.swap β c) r c i j +
        colChain (x * Equiv.swap β c * Equiv.swap r c) r β i j = colChain x r c i j := by
  have hrc : r ≠ c := hβ.ne
  unfold colChain
  rw [mul_swap_apply_right, mul_swap_apply_of_ne x hrβ hrc, mul_swap_apply_left,
    mul_swap_apply_of_ne _ (Ne.symm hrβ) (Ne.symm hcβ), mul_swap_apply_right,
    mul_swap_apply_left, hx, hβ.arcInd_split i, hα.arcInd_split j]
  ring

end Three

/-! ### The cells around the point -/

namespace RectB

variable (ρ : RectB n) {u₀ v₀ g₀ h₀ : Fin n}

/-- A rectangle contains the north-east cell of a block and none of the three others exactly when
its lower left corner is the central point of the block. -/
theorem chain_ne_iff (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀) :
    (ρ.chain (u₀, h₀) = 0 ∧ ρ.chain (v₀, h₀) = 1 ∧ ρ.chain (u₀, g₀) = 0 ∧ ρ.chain (v₀, g₀) = 0) ↔
      ρ.left = v₀ ∧ ρ.bottom = h₀ := by
  have hl := ρ.left_ne_right
  have hb := ρ.bottom_ne_top
  rw [RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff, RectB.chain_eq_zero_iff,
    RectB.chain_eq_zero_iff]
  simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
  omega

/-- A rectangle contains the north-west cell of a block and none of the three others exactly when
its lower right corner is the central point of the block. -/
theorem chain_nw_iff (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀) :
    (ρ.chain (u₀, h₀) = 1 ∧ ρ.chain (v₀, h₀) = 0 ∧ ρ.chain (u₀, g₀) = 0 ∧ ρ.chain (v₀, g₀) = 0) ↔
      ρ.right = v₀ ∧ ρ.bottom = h₀ := by
  have hl := ρ.left_ne_right
  have hb := ρ.bottom_ne_top
  rw [RectB.chain_eq_one_iff, RectB.chain_eq_zero_iff, RectB.chain_eq_zero_iff,
    RectB.chain_eq_zero_iff]
  simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
  omega

/-- A rectangle contains the two southern cells of a block and not the two northern ones exactly
when the central point of the block lies inside its upper side. -/
theorem chain_south_iff (hu : (u₀ : ℕ) + 1 = v₀) (hg : (g₀ : ℕ) + 1 = h₀) :
    (ρ.chain (u₀, h₀) = 0 ∧ ρ.chain (v₀, h₀) = 0 ∧ ρ.chain (u₀, g₀) = 1 ∧ ρ.chain (v₀, g₀) = 1) ↔
      ρ.top = h₀ ∧ InOpenArc ρ.left ρ.right v₀ := by
  have hl := ρ.left_ne_right
  have hb := ρ.bottom_ne_top
  rw [RectB.chain_eq_zero_iff, RectB.chain_eq_zero_iff, RectB.chain_eq_one_iff,
    RectB.chain_eq_one_iff]
  simp only [InArc, InOpenArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
  omega

end RectB

/-! ### Counting operators -/

namespace Diagram

variable (G : Diagram n) {k : Type*} [CommRing k]

/-- A counting operator maps the span of the generators with states in a set `A` into the span
of the generators with states in `A'` when every counted rectangle starting in `A` ends in
`A'`. -/
theorem weightedChainOp_mem_supported (B : Finset (Fin n)) (w : EmptyRectB n → k)
    (cond : RectB n → Prop) [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ)
    {A A' : Set (Equiv.Perm (Fin n))}
    (h : ∀ r : EmptyRectB n, cond r.rect → r.src ∈ A → r.tgt ∈ A')
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k {g | g.1 ∈ A}) :
    G.weightedChainOp k B w cond ch z ∈ Finsupp.supported k k {g | g.1 ∈ A'} := by
  rw [weightedChainOp, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
  have hgA : g.1 ∈ A := (Finsupp.mem_supported k z).1 hz hg
  have hr' : r.src = g.1 := (Finset.mem_filter.1 hr).2
  split_ifs with hc
  · refine Submodule.smul_mem _ _ ?_
    unfold chainTermOn
    split_ifs
    · exact Finsupp.single_mem_supported k _ (h r hc (hr' ▸ hgA))
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

section Return

variable {B₀ B₁ B₂ B₃ B₄ : Finset (Fin n)} {w₀ w₁ w₂ w₃ w₄ : EmptyRectB n → k}
  {cond₀ cond₁ cond₂ cond₃ cond₄ : RectB n → Prop} [DecidablePred cond₀] [DecidablePred cond₁]
  [DecidablePred cond₂] [DecidablePred cond₃] [DecidablePred cond₄]
  {ch₀ ch₁ ch₂ ch₃ ch₄ : RectB n → Fin n × Fin n → ℤ}

/-- Five counting operators, for five kinds of rectangles, and a set `Z` of states: if every
rectangle of the kind zero followed by rectangles of the kinds one and two ends in `Z`, a
rectangle of the kind one followed by one of the kind two leads from `Z` to `Z`, and no
rectangle of the kind three starting in `Z` is followed by a rectangle of the kind four, then the
composite of the five operators, with the composite of the operators one and two repeated at
least once, is zero. -/
theorem weightedChainOp_return_eq_zero_of_stable (Z : Set (Equiv.Perm (Fin n)))
    (h3 : ∀ r₀ r₁ r₂ : EmptyRectB n, cond₀ r₀.rect → cond₁ r₁.rect → cond₂ r₂.rect →
      r₀.tgt = r₁.src → r₁.tgt = r₂.src → r₂.tgt ∈ Z)
    (h2 : ∀ r₁ r₂ : EmptyRectB n, cond₁ r₁.rect → cond₂ r₂.rect → r₁.tgt = r₂.src →
      r₁.src ∈ Z → r₂.tgt ∈ Z)
    (h0 : ∀ r₁ r₂ : EmptyRectB n, cond₃ r₁.rect → cond₄ r₂.rect → r₁.tgt = r₂.src →
      r₁.src ∉ Z) (t : ℕ) :
    G.weightedChainOp k B₄ w₄ cond₄ ch₄ ∘ₗ G.weightedChainOp k B₃ w₃ cond₃ ch₃ ∘ₗ
      ((G.weightedChainOp k B₂ w₂ cond₂ ch₂ ∘ₗ G.weightedChainOp k B₁ w₁ cond₁ ch₁) ^ (t + 1)) ∘ₗ
        G.weightedChainOp k B₀ w₀ cond₀ ch₀ = 0 := by
  have s₀ : ∀ z, G.weightedChainOp k B₀ w₀ cond₀ ch₀ z ∈ Finsupp.supported k k
      {g | g.1 ∈ {y | ∃ r₀ : EmptyRectB n, cond₀ r₀.rect ∧ r₀.tgt = y}} := by
    intro z
    refine G.weightedChainOp_mem_supported B₀ w₀ cond₀ ch₀ (A := Set.univ) (fun r hc _ => ?_)
      (by simp)
    exact ⟨r, hc, rfl⟩
  have s₁ : ∀ z ∈ Finsupp.supported k k
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ {y | ∃ r₀ : EmptyRectB n,
        cond₀ r₀.rect ∧ r₀.tgt = y}},
      G.weightedChainOp k B₁ w₁ cond₁ ch₁ z ∈ Finsupp.supported k k
        {g | g.1 ∈ {y | ∃ r₀ r₁ : EmptyRectB n, cond₀ r₀.rect ∧ cond₁ r₁.rect ∧
          r₀.tgt = r₁.src ∧ r₁.tgt = y}} := by
    intro z hz
    refine G.weightedChainOp_mem_supported B₁ w₁ cond₁ ch₁ (fun r hc hr => ?_) hz
    obtain ⟨r₀, hc₀, h₀⟩ := hr
    exact ⟨r₀, r, hc₀, hc, h₀, rfl⟩
  have s₂ : ∀ z ∈ Finsupp.supported k k
      {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ {y | ∃ r₀ r₁ : EmptyRectB n,
        cond₀ r₀.rect ∧ cond₁ r₁.rect ∧ r₀.tgt = r₁.src ∧ r₁.tgt = y}},
      G.weightedChainOp k B₂ w₂ cond₂ ch₂ z ∈ Finsupp.supported k k {g | g.1 ∈ Z} := by
    intro z hz
    refine G.weightedChainOp_mem_supported B₂ w₂ cond₂ ch₂ (fun r hc hr => ?_) hz
    obtain ⟨r₀, r₁, hc₀, hc₁, h₀₁, h₁⟩ := hr
    exact h3 r₀ r₁ r hc₀ hc₁ hc h₀₁ h₁
  have s₃ : ∀ z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ Z},
      G.weightedChainOp k B₂ w₂ cond₂ ch₂ (G.weightedChainOp k B₁ w₁ cond₁ ch₁ z) ∈
        Finsupp.supported k k {g | g.1 ∈ Z} := by
    intro z hz
    refine G.weightedChainOp_mem_supported B₂ w₂ cond₂ ch₂
      (A := {y | ∃ r₁ : EmptyRectB n, cond₁ r₁.rect ∧ r₁.src ∈ Z ∧ r₁.tgt = y})
      (fun r hc hr => ?_)
      (G.weightedChainOp_mem_supported B₁ w₁ cond₁ ch₁ (fun r hc hZ => ?_) hz)
    · obtain ⟨r₁, hc₁, hZ, h₁⟩ := hr
      exact h2 r₁ r hc₁ hc h₁ hZ
    · exact ⟨r, hc, hZ, rfl⟩
  have s₄ : ∀ z ∈ Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 ∈ Z},
      G.weightedChainOp k B₄ w₄ cond₄ ch₄ (G.weightedChainOp k B₃ w₃ cond₃ ch₃ z) = 0 := by
    intro z hz
    have h : G.weightedChainOp k B₄ w₄ cond₄ ch₄ (G.weightedChainOp k B₃ w₃ cond₃ ch₃ z) ∈
        Finsupp.supported k k {g | g.1 ∈ (∅ : Set (Equiv.Perm (Fin n)))} := by
      refine G.weightedChainOp_mem_supported B₄ w₄ cond₄ ch₄
        (A := {y | ∃ r₁ : EmptyRectB n, cond₃ r₁.rect ∧ r₁.src ∈ Z ∧ r₁.tgt = y})
        (fun r hc hr => ?_)
        (G.weightedChainOp_mem_supported B₃ w₃ cond₃ ch₃ (fun r hc hZ => ?_) hz)
      · obtain ⟨r₁, hc₁, hZ, h₁⟩ := hr
        exact h0 r₁ r hc₁ hc h₁ hZ
      · exact ⟨r, hc, hZ, rfl⟩
    simpa [Finsupp.supported_empty] using h
  have s₅ : ∀ z, ((G.weightedChainOp k B₂ w₂ cond₂ ch₂ ∘ₗ
      G.weightedChainOp k B₁ w₁ cond₁ ch₁) ^ (t + 1)) (G.weightedChainOp k B₀ w₀ cond₀ ch₀ z) ∈
        Finsupp.supported k k {g | g.1 ∈ Z} := by
    intro z
    induction t with
    | zero =>
      rw [zero_add, pow_one]
      exact s₂ _ (s₁ _ (s₀ z))
    | succ t ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact s₃ _ ih
  exact LinearMap.ext fun z => s₄ _ (s₅ z)

/-- **No return after a round.**  Let five operators count rectangles of five kinds around a
point `(β, α)`: those with the point as their upper right corner, with the point inside their
left side, inside their right side, inside their lower side, and with the point as their upper
left corner.  The composite of the five, with the composite of the second and the third repeated
at least once, is zero. -/
theorem weightedChainOp_return_eq_zero {β α : Fin n}
    (h₀ : ∀ r, cond₀ r → r.right = β ∧ r.top = α)
    (h₁ : ∀ r, cond₁ r → r.left = β ∧ InOpenArc r.bottom r.top α)
    (h₂ : ∀ r, cond₂ r → r.right = β ∧ InOpenArc r.bottom r.top α)
    (h₃ : ∀ r, cond₃ r → r.bottom = α ∧ InOpenArc r.left r.right β)
    (h₄ : ∀ r, cond₄ r → r.left = β ∧ r.top = α) (t : ℕ) :
    G.weightedChainOp k B₄ w₄ cond₄ ch₄ ∘ₗ G.weightedChainOp k B₃ w₃ cond₃ ch₃ ∘ₗ
      ((G.weightedChainOp k B₂ w₂ cond₂ ch₂ ∘ₗ G.weightedChainOp k B₁ w₁ cond₁ ch₁) ^ (t + 1)) ∘ₗ
        G.weightedChainOp k B₀ w₀ cond₀ ch₀ = 0 :=
  G.weightedChainOp_return_eq_zero_of_stable {x | IsBlockedAt β α x}
    (fun _ _ _ hc₀ hc₁ hc₂ h₀₁ h₁₂ =>
      EmptyRectB.isBlockedAt_tgt_of_three h₀₁ h₁₂ (h₀ _ hc₀) (h₁ _ hc₁) (h₂ _ hc₂))
    (fun _ _ hc₁ hc₂ h hZ => EmptyRectB.isBlockedAt_tgt h hZ (h₁ _ hc₁) (h₂ _ hc₂))
    (fun _ _ hc₃ hc₄ h => EmptyRectB.not_isBlockedAt_src h (h₃ _ hc₃) (h₄ _ hc₄)) t

/-- **No return after a round**, for the configuration turned by a half-turn.  Let five operators
count rectangles of five kinds around a point `(β, α)`: those with the point as their lower left
corner, with the point inside their right side, inside their left side, inside their upper side,
and with the point as their lower right corner.  The composite of the five, with the composite of
the second and the third repeated at least once, is zero. -/
theorem weightedChainOp_return_eq_zero' {β α : Fin n}
    (h₀ : ∀ r, cond₀ r → r.left = β ∧ r.bottom = α)
    (h₁ : ∀ r, cond₁ r → r.right = β ∧ InOpenArc r.bottom r.top α)
    (h₂ : ∀ r, cond₂ r → r.left = β ∧ InOpenArc r.bottom r.top α)
    (h₃ : ∀ r, cond₃ r → r.top = α ∧ InOpenArc r.left r.right β)
    (h₄ : ∀ r, cond₄ r → r.right = β ∧ r.bottom = α) (t : ℕ) :
    G.weightedChainOp k B₄ w₄ cond₄ ch₄ ∘ₗ G.weightedChainOp k B₃ w₃ cond₃ ch₃ ∘ₗ
      ((G.weightedChainOp k B₂ w₂ cond₂ ch₂ ∘ₗ G.weightedChainOp k B₁ w₁ cond₁ ch₁) ^ (t + 1)) ∘ₗ
        G.weightedChainOp k B₀ w₀ cond₀ ch₀ = 0 :=
  G.weightedChainOp_return_eq_zero_of_stable {x | IsBlockedAt β.rev α.rev (halfTurn x)}
    (fun _ _ _ hc₀ hc₁ hc₂ h₀₁ h₁₂ =>
      EmptyRectB.isBlockedAt_halfTurn_tgt_of_three h₀₁ h₁₂ (h₀ _ hc₀) (h₁ _ hc₁) (h₂ _ hc₂))
    (fun _ _ hc₁ hc₂ h hZ => EmptyRectB.isBlockedAt_halfTurn_tgt h hZ (h₁ _ hc₁) (h₂ _ hc₂))
    (fun _ _ hc₃ hc₄ h => EmptyRectB.not_isBlockedAt_halfTurn_src h (h₃ _ hc₃) (h₄ _ hc₄)) t

end Return

end Diagram

end Grid
