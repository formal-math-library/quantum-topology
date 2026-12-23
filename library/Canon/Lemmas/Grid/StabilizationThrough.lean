/-
Stabilization: the empty rectangles of the small grid as empty rectangles and as juxtapositions of
three empty rectangles of the large grid.
-/
import Canon.Lemmas.Grid.PointReturn
import Canon.Lemmas.Grid.SignRestrictionThree
import Canon.Lemmas.Grid.SignedStabilizationInsert
import Canon.Lemmas.Grid.StabilizationKinds
import Canon.Lemmas.Grid.StabilizationProjection

/-!
# The count of all empty rectangles of a grid diagram inside a stabilization

Let `G'` be a stabilization of the grid diagram `G` next to an `X`: the row `j` is split, the new
column `p` stands next to the column `c` of the `X` of that row, and the four cells of the block
meet in the lattice point `(c.succ, j.succ)`.  The section `Grid.Diagram.stabEmbed` inserts that
point into the grid states of `G`.

An empty rectangle of `G` that does not contain the cell `(c, j)` is, on the image of the
section, an empty rectangle of `G'` away from the block
(`Grid.Diagram.weightedChainOp_stabEmbed_of_outside`).  An empty rectangle of `G` that contains
the cell `(c, j)` is not an empty rectangle of `G'`, since the inserted point lies inside it: it
is the juxtaposition of three empty rectangles of `G'`, one leaving the point, one with the
point inside a horizontal side and one returning to the point
(`Grid.Diagram.weightedChainOp_three_stabEmbed` for the rectangles with the point as upper right
corner, inside the lower side and as upper left corner;
`Grid.Diagram.weightedChainOp_three_stabEmbed'` for the configuration turned by a half-turn),
with the opposite of the product of the three signs when the signs of `G` are given by those of
`G'` (`Grid.IsSignRestrictionThrough`, `Grid.IsSignRestrictionThrough'`).

## Main results

* `Grid.Diagram.StabX.stabOp_comp_stabEmbed_of_blockOne`,
  `Grid.Diagram.StabX.stabOp_comp_stabEmbed_of_blockTwo`: in terms of the operators
  `Grid.Diagram.stabOp` of the stabilized diagram, for the two patterns of the block: the
  section carries the signed count of all empty rectangles of `G` to the count of the rectangles
  away from the block minus the composite of the three counts.
-/

open MonomialGenerators

namespace Grid

variable {n : ℕ}

/-- The multiplicities of the rectangle that starts at `x` with columns `a`, `b` are not
negative. -/
theorem colChain_nonneg (x : Equiv.Perm (Fin n)) (a b i j : Fin n) : 0 ≤ colChain x a b i j := by
  unfold colChain arcInd
  split_ifs <;> norm_num

/-- For signs given along the three rectangles through the inserted point, the product of the
values of the signs of the large grid on the three rectangles is the opposite of the value of
the sign of the small grid on the rectangle through the point. -/
theorem IsSignRestrictionThrough.colSign_mul {v h : Fin (n + 1)} {S : EmptyRectB n → ℤˣ}
    {S' : EmptyRectB (n + 1) → ℤˣ} (hS : IsSignRestrictionThrough v h S S') (k : Type*) [Ring k]
    (x : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) (he : EmptyAt x a b)
    (he₀ : EmptyAt (insertPoint v h x) (v.succAbove a) v)
    (he₁ : EmptyAt (insertPoint v h x * Equiv.swap (v.succAbove a) v) (v.succAbove a)
      (v.succAbove b))
    (he₂ : EmptyAt (insertPoint v h x * Equiv.swap (v.succAbove a) v *
      Equiv.swap (v.succAbove a) (v.succAbove b)) v (v.succAbove b)) :
    colSign k S' (insertPoint v h x) (v.succAbove a) v *
        (colSign k S' (insertPoint v h x * Equiv.swap (v.succAbove a) v) (v.succAbove a)
            (v.succAbove b) *
          colSign k S' (insertPoint v h x * Equiv.swap (v.succAbove a) v *
            Equiv.swap (v.succAbove a) (v.succAbove b)) v (v.succAbove b)) =
      -colSign k S x a b := by
  rw [colSign_ofCols k S x a b hab he, colSign_ofCols k S' _ _ _ (Fin.succAbove_ne v a) he₀,
    colSign_ofCols k S' _ _ _ (Fin.succAbove_right_injective.ne hab) he₁,
    colSign_ofCols k S' _ _ _ (Fin.succAbove_ne v b).symm he₂,
    hS (EmptyRectB.ofCols x a b hab he) (EmptyRectB.ofCols _ _ _ (Fin.succAbove_ne v a) he₀)
      (EmptyRectB.ofCols _ _ _ (Fin.succAbove_right_injective.ne hab) he₁)
      (EmptyRectB.ofCols _ _ _ (Fin.succAbove_ne v b).symm he₂) rfl rfl rfl rfl rfl rfl rfl rfl
      rfl,
    Units.val_neg, Units.val_mul, Units.val_mul, Int.cast_neg, Int.cast_mul, Int.cast_mul,
    neg_neg]
  exact (mul_assoc _ _ _).symm

/-- A rectangle given by its initial state and its columns contains a cell exactly when the
column of the cell lies between its vertical sides and the row between its horizontal sides. -/
theorem colChain_eq_one_iff (x : Equiv.Perm (Fin n)) (a b i r : Fin n) :
    colChain x a b i r = 1 ↔ InArc a b i ∧ InArc (x a) (x b) r := by
  unfold colChain arcInd
  split_ifs <;> simp_all

/-- A rectangle of the old state through the split square, as three rectangles of the state with
the inserted point: the first with the point as its lower left corner, the second with the point
inside its upper side, the third with the point as its lower right corner. -/
theorem emptyAt_three_insertPoint_iff' {c j : Fin n} (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    ((c.succ ≠ c.succ.succAbove b ∧
        EmptyAt (insertPoint c.succ j.succ x) c.succ (c.succ.succAbove b)) ∧
      (c.succ.succAbove a ≠ c.succ.succAbove b ∧
        EmptyAt (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b))
          (c.succ.succAbove a) (c.succ.succAbove b) ∧
        InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) c.succ) ∧
      c.succ.succAbove a ≠ c.succ ∧
        EmptyAt (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b) *
          Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b)) (c.succ.succAbove a) c.succ) ↔
      a ≠ b ∧ EmptyAt x a b ∧ colChain x a b c j = 1 := by
  have h3 := emptyAt_three_iff' (x := insertPoint c.succ j.succ x) (β := c.succ) (α := j.succ)
    (c := c.succ.succAbove b) (r := c.succ.succAbove a) (insertPoint_apply_self _ _ _)
    (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
  have hi := inOpenArc_insertPoint_iff (c := c) (j := j) (x := x) (a := a) (b := b)
  have hc := colChain_eq_one_iff x a b c j
  have hne : c.succ.succAbove a ≠ c.succ.succAbove b ↔ a ≠ b :=
    Fin.succAbove_right_injective.ne_iff
  constructor
  · rintro ⟨⟨-, e₀⟩, ⟨hab, e₁, hI⟩, -, e₂⟩
    obtain ⟨he, hin⟩ := hi.1 (h3.1 ⟨e₀, hI, e₁, e₂⟩)
    exact ⟨hne.1 hab, he, hc.2 hin⟩
  · rintro ⟨hab, he, hch⟩
    obtain ⟨e₀, hI, e₁, e₂⟩ := h3.2 (hi.2 ⟨he, hc.1 hch⟩)
    exact ⟨⟨(Fin.succAbove_ne _ _).symm, e₀⟩, ⟨hne.2 hab, e₁, hI⟩, Fin.succAbove_ne _ _, e₂⟩

namespace Diagram

variable {k : Type*} [CommRing k]

/-- The value of a signed count of empty rectangles on a generator, as a sum over the columns of
the left and right sides of the rectangles; the condition and the recorded 2-chain are given on
the rectangle from `x` with columns `a`, `b` by `cond' a b` and `ch' a b`. -/
theorem weightedChainOp_single_eq_sum_columns (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (cond : RectB n → Prop) [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ)
    (cond' : Fin n → Fin n → Prop) [DecidableRel cond'] (ch' : Fin n → Fin n → Fin n × Fin n → ℤ)
    (hcond : ∀ a b hab h, cond (EmptyRectB.ofCols x a b hab h).rect ↔ cond' a b)
    (hch : ∀ a b hab h, ch (EmptyRectB.ofCols x a b hab h).rect = ch' a b) :
    G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond ch (Finsupp.single (x, m) 1) =
      ∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧ cond' a b
        then Finsupp.single (x * Equiv.swap a b, m + G.chainExponent (ch' a b)) (colSign k S x a b)
        else 0 := by
  rw [weightedChainOp_single, ← Finset.sum_filter, Finset.filter_filter]
  refine EmptyRectB.sum_filter_src x (fun r => cond r.rect)
    (fun r => (((S r : ℤˣ) : ℤ) : k) • G.chainTermOn k ∅ m (ch r.rect) r.tgt) cond'
    (fun a b => Finsupp.single (x * Equiv.swap a b, m + G.chainExponent (ch' a b))
      (colSign k S x a b)) hcond ?_
  intro a b hab h
  rw [hch, colSign_ofCols k S x a b hab h, chainTermOn,
    if_pos fun c hc => absurd hc (Finset.notMem_empty c), Finsupp.smul_single, smul_eq_mul,
    mul_one]
  rfl

/-- The count of all empty rectangles is the sum of the count of those that do not contain a
given cell and of the count of those that do. -/
theorem rectOp_empty_eq_add (G : Diagram n) (S : EmptyRectB n → ℤˣ) (c j : Fin n) :
    G.rectOp k S ∅ =
      G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) (fun r => r.chain (c, j) = 0)
          RectB.chain +
        G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) (fun r => r.chain (c, j) = 1)
          RectB.chain := by
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ a
  rw [single_eq_smul_single_one, map_smul, map_smul]
  congr 1
  rw [LinearMap.add_apply, rectOp, weightedChainOp_single, weightedChainOp_single,
    weightedChainOp_single, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases r.rect.chain_eq_zero_or_eq_one (c, j) with h | h
  · rw [if_pos trivial, if_pos h, if_neg (by rw [h]; norm_num), add_zero]
  · rw [if_pos trivial, if_neg (by rw [h]; norm_num), if_pos h, zero_add]

/-- **Three counts through a point, first form.**  On a generator whose state passes through the
point `(β, α)`, the composite of the signed counts of the empty rectangles with the point as
upper right corner, then inside the lower side, then as upper left corner, the variable of the
column `p` not being recorded: a sum over the columns `a` of the left side of the first
rectangle and `b` of the right side of the second one. -/
theorem weightedChainOp_three_single (G : Diagram n) (S : EmptyRectB n → ℤˣ) (p : Fin n)
    {β α : Fin n} {cond₀ cond₁ cond₂ : RectB n → Prop} [DecidablePred cond₀] [DecidablePred cond₁]
    [DecidablePred cond₂]
    (h₀ : ∀ r : RectB n, cond₀ r ↔ r.right = β ∧ r.top = α)
    (h₁ : ∀ r : RectB n, cond₁ r ↔ r.bottom = α ∧ InOpenArc r.left r.right β)
    (h₂ : ∀ r : RectB n, cond₂ r ↔ r.left = β ∧ r.top = α)
    {x : Equiv.Perm (Fin n)} (hx : x β = α) (m : Fin n → ℕ) :
    G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond₂
        (fun r => Function.update r.chain (p, G.O p) 0)
      (G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond₁
        (fun r => Function.update r.chain (p, G.O p) 0)
      (G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond₀
        (fun r => Function.update r.chain (p, G.O p) 0) (Finsupp.single (x, m) 1))) =
      ∑ a, ∑ b,
        if (a ≠ β ∧ ∀ i, InOpenArc a β i → ¬ InOpenArc (x a) (x β) (x i)) ∧
            (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc ((x * Equiv.swap a β) a)
              ((x * Equiv.swap a β) b) ((x * Equiv.swap a β) i)) ∧ InOpenArc a b β) ∧
            (β ≠ b ∧ ∀ i, InOpenArc β b i →
              ¬ InOpenArc ((x * Equiv.swap a β * Equiv.swap a b) β)
                ((x * Equiv.swap a β * Equiv.swap a b) b)
                ((x * Equiv.swap a β * Equiv.swap a b) i)) then
          Finsupp.single (x * Equiv.swap a β * Equiv.swap a b * Equiv.swap β b,
            m + G.chainExponent
                (Function.update (Function.uncurry (colChain x a β)) (p, G.O p) 0) +
              G.chainExponent (Function.update
                (Function.uncurry (colChain (x * Equiv.swap a β) a b)) (p, G.O p) 0) +
              G.chainExponent (Function.update (Function.uncurry
                (colChain (x * Equiv.swap a β * Equiv.swap a b) β b)) (p, G.O p) 0))
            (colSign k S x a β * (colSign k S (x * Equiv.swap a β) a b *
              colSign k S (x * Equiv.swap a β * Equiv.swap a b) β b))
        else 0 := by
  have hch : ∀ (y : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) (h : EmptyAt y a b),
      Function.update (EmptyRectB.ofCols y a b hab h).rect.chain (p, G.O p) 0 =
        Function.update (Function.uncurry (colChain y a b)) (p, G.O p) 0 := fun y a b hab h => by
    rw [show (EmptyRectB.ofCols y a b hab h).rect.chain = Function.uncurry (colChain y a b) from
      funext fun q => RectB.chain_apply _ q]
  -- the first rectangle
  have stepA : G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond₀
      (fun r => Function.update r.chain (p, G.O p) 0) (Finsupp.single (x, m) 1) =
      ∑ a, if a ≠ β ∧ ∀ i, InOpenArc a β i → ¬ InOpenArc (x a) (x β) (x i) then
        Finsupp.single (x * Equiv.swap a β, m + G.chainExponent
          (Function.update (Function.uncurry (colChain x a β)) (p, G.O p) 0))
          (colSign k S x a β) else 0 := by
    rw [G.weightedChainOp_single_eq_sum_columns S cond₀ _ x m (fun a b => b = β ∧ x b = α)
      (fun a b => Function.update (Function.uncurry (colChain x a b)) (p, G.O p) 0)
      (fun a b hab h => h₀ _) (fun a b hab h => hch x a b hab h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single β (fun b _ hb => if_neg fun h => hb h.2.2.1)
      (fun h => absurd (Finset.mem_univ _) h)]
    exact if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, hx⟩⟩ rfl rfl
  -- the second rectangle
  have stepB : ∀ (a : Fin n) (M : Fin n → ℕ),
      G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond₁
        (fun r => Function.update r.chain (p, G.O p) 0)
        (Finsupp.single (x * Equiv.swap a β, M) 1) =
      ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc ((x * Equiv.swap a β) a)
          ((x * Equiv.swap a β) b) ((x * Equiv.swap a β) i)) ∧ InOpenArc a b β then
        Finsupp.single (x * Equiv.swap a β * Equiv.swap a b, M + G.chainExponent
          (Function.update (Function.uncurry (colChain (x * Equiv.swap a β) a b)) (p, G.O p) 0))
          (colSign k S (x * Equiv.swap a β) a b) else 0 := by
    intro a M
    have hxa : (x * Equiv.swap a β) a = α := (mul_swap_apply_left x a β).trans hx
    have key : ∀ a' : Fin n, (x * Equiv.swap a β) a' = α → a' = a := fun a' h =>
      (x * Equiv.swap a β).injective (h.trans hxa.symm)
    rw [G.weightedChainOp_single_eq_sum_columns S cond₁ _ (x * Equiv.swap a β) M
      (fun a' b => (x * Equiv.swap a β) a' = α ∧ InOpenArc a' b β)
      (fun a' b => Function.update (Function.uncurry (colChain (x * Equiv.swap a β) a' b))
        (p, G.O p) 0)
      (fun a' b hab h => h₁ _) (fun a' b hab h => hch _ a' b hab h)]
    rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun b _ =>
      if_neg fun h => ha' (key a' h.2.2.1)) (fun h => absurd (Finset.mem_univ _) h)]
    exact Finset.sum_congr rfl fun b _ =>
      if_congr ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, hxa, h.2.2⟩⟩ rfl rfl
  -- the third rectangle
  have stepC : ∀ (a b : Fin n) (M : Fin n → ℕ),
      G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond₂
        (fun r => Function.update r.chain (p, G.O p) 0)
        (Finsupp.single (x * Equiv.swap a β * Equiv.swap a b, M) 1) =
      if β ≠ b ∧ ∀ i, InOpenArc β b i →
          ¬ InOpenArc ((x * Equiv.swap a β * Equiv.swap a b) β)
            ((x * Equiv.swap a β * Equiv.swap a b) b)
            ((x * Equiv.swap a β * Equiv.swap a b) i) then
        Finsupp.single (x * Equiv.swap a β * Equiv.swap a b * Equiv.swap β b,
          M + G.chainExponent (Function.update (Function.uncurry
            (colChain (x * Equiv.swap a β * Equiv.swap a b) β b)) (p, G.O p) 0))
          (colSign k S (x * Equiv.swap a β * Equiv.swap a b) β b) else 0 := by
    intro a b M
    have hxb : (x * Equiv.swap a β * Equiv.swap a b) b = α :=
      (mul_swap_apply_right _ a b).trans ((mul_swap_apply_left x a β).trans hx)
    have key : ∀ b' : Fin n, (x * Equiv.swap a β * Equiv.swap a b) b' = α → b' = b :=
      fun b' h => (x * Equiv.swap a β * Equiv.swap a b).injective (h.trans hxb.symm)
    rw [G.weightedChainOp_single_eq_sum_columns S cond₂ _ (x * Equiv.swap a β * Equiv.swap a b) M
      (fun a' b' => a' = β ∧ (x * Equiv.swap a β * Equiv.swap a b) b' = α)
      (fun a' b' => Function.update (Function.uncurry
        (colChain (x * Equiv.swap a β * Equiv.swap a b) a' b')) (p, G.O p) 0)
      (fun a' b' hab h => h₂ _) (fun a' b' hab h => hch _ a' b' hab h)]
    rw [Finset.sum_eq_single β (fun a' _ ha' => Finset.sum_eq_zero fun b' _ =>
      if_neg fun h => ha' h.2.2.1) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single b (fun b' _ hb' => if_neg fun h => hb' (key b' h.2.2.2))
      (fun h => absurd (Finset.mem_univ _) h)]
    exact if_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl, hxb⟩⟩ rfl rfl
  rw [stepA, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hA : a ≠ β ∧ ∀ i, InOpenArc a β i → ¬ InOpenArc (x a) (x β) (x i)
  · rw [if_pos hA, single_eq_smul_single_one, map_smul, map_smul, stepB, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hB : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc ((x * Equiv.swap a β) a)
        ((x * Equiv.swap a β) b) ((x * Equiv.swap a β) i)) ∧ InOpenArc a b β
    · rw [if_pos hB, single_eq_smul_single_one, map_smul, stepC]
      by_cases hC : β ≠ b ∧ ∀ i, InOpenArc β b i →
          ¬ InOpenArc ((x * Equiv.swap a β * Equiv.swap a b) β)
            ((x * Equiv.swap a β * Equiv.swap a b) b)
            ((x * Equiv.swap a β * Equiv.swap a b) i)
      · rw [if_pos hC, if_pos ⟨hA, hB, hC⟩, Finsupp.smul_single, Finsupp.smul_single,
          smul_eq_mul, smul_eq_mul]
      · rw [if_neg hC, if_neg fun h => hC h.2.2, smul_zero, smul_zero]
    · rw [if_neg hB, map_zero, smul_zero, if_neg fun h => hB h.2.1]
  · rw [if_neg hA, map_zero, map_zero]
    exact (Finset.sum_eq_zero fun b _ => if_neg fun h => hA h.1).symm

/-- The value on a generator of a signed count of empty rectangles that does not record the
multiplicity at one cell, as a sum over the columns of the left and right sides of the
rectangles. -/
theorem weightedChainOp_update_single_eq_sum_columns (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (cond : RectB n → Prop) [DecidablePred cond] (q₀ : Fin n × Fin n)
    (y : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (Q : Fin n → Fin n → Prop) [DecidableRel Q]
    (hcond : ∀ a b hab h, cond (EmptyRectB.ofCols y a b hab h).rect ↔ Q a b) :
    G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond
        (fun r => Function.update r.chain q₀ 0) (Finsupp.single (y, m) 1) =
      ∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (y a) (y b) (y i)) ∧ Q a b
        then Finsupp.single (y * Equiv.swap a b,
          m + G.chainExponent (Function.update (Function.uncurry (colChain y a b)) q₀ 0))
          (colSign k S y a b)
        else 0 :=
  G.weightedChainOp_single_eq_sum_columns S cond _ y m Q
    (fun a b => Function.update (Function.uncurry (colChain y a b)) q₀ 0) hcond
    (fun _ _ _ _ => congrArg (fun C => Function.update C q₀ 0)
      (funext fun q => RectB.chain_apply _ q))

/-- The count of the empty rectangles with a point `(β, α)` of the state as their lower left
corner and with 2-chains satisfying `Φ`, on a generator: a sum over the columns of their right
sides. -/
theorem weightedChainOp_single_of_left_bottom (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    {cond : RectB n → Prop} [DecidablePred cond] (q₀ : Fin n × Fin n) {β α : Fin n}
    {Φ : (Fin n × Fin n → ℤ) → Prop} [DecidablePred Φ]
    (hcond : ∀ r : RectB n, cond r ↔ (r.left = β ∧ r.bottom = α) ∧ Φ r.chain)
    {y : Equiv.Perm (Fin n)} (hy : y β = α) (m : Fin n → ℕ) :
    G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond
        (fun r => Function.update r.chain q₀ 0) (Finsupp.single (y, m) 1) =
      ∑ b, if β ≠ b ∧ (∀ i, InOpenArc β b i → ¬ InOpenArc (y β) (y b) (y i)) ∧
          Φ (Function.uncurry (colChain y β b))
        then Finsupp.single (y * Equiv.swap β b,
          m + G.chainExponent (Function.update (Function.uncurry (colChain y β b)) q₀ 0))
          (colSign k S y β b)
        else 0 := by
  rw [G.weightedChainOp_update_single_eq_sum_columns S cond q₀ y m
    (fun a b => a = β ∧ Φ (Function.uncurry (colChain y a b)))
    (fun a b hab h => by
      rw [hcond, show (EmptyRectB.ofCols y a b hab h).rect.chain = Function.uncurry (colChain y a b)
        from funext fun q => RectB.chain_apply _ q]
      refine and_congr_left fun _ => ⟨fun h' => h'.1, fun h' => ⟨h', ?_⟩⟩
      show y a = α
      rw [h', hy])]
  rw [Finset.sum_eq_single β
    (fun a _ ha => Finset.sum_eq_zero fun b _ => if_neg fun h => ha h.2.2.1)
    (fun h => absurd (Finset.mem_univ β) h)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : β ≠ b ∧ (∀ i, InOpenArc β b i → ¬ InOpenArc (y β) (y b) (y i)) ∧
      Φ (Function.uncurry (colChain y β b))
  · rw [if_pos h, if_pos ⟨h.1, h.2.1, rfl, h.2.2⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.2⟩]

/-- The count of the empty rectangles with a point `(β, α)` inside their upper side and with
2-chains satisfying `Φ`, on a generator whose state has its point of the horizontal circle `α` on
the vertical circle `b₁`: a sum over the columns of their left sides. -/
theorem weightedChainOp_single_of_top (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    {cond : RectB n → Prop} [DecidablePred cond] (q₀ : Fin n × Fin n) {β α : Fin n}
    {Φ : (Fin n × Fin n → ℤ) → Prop} [DecidablePred Φ]
    (hcond : ∀ r : RectB n, cond r ↔ (r.top = α ∧ InOpenArc r.left r.right β) ∧ Φ r.chain)
    {y : Equiv.Perm (Fin n)} {b₁ : Fin n} (hy : y b₁ = α) (m : Fin n → ℕ) :
    G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond
        (fun r => Function.update r.chain q₀ 0) (Finsupp.single (y, m) 1) =
      ∑ a, if a ≠ b₁ ∧ (∀ i, InOpenArc a b₁ i → ¬ InOpenArc (y a) (y b₁) (y i)) ∧
          InOpenArc a b₁ β ∧ Φ (Function.uncurry (colChain y a b₁))
        then Finsupp.single (y * Equiv.swap a b₁,
          m + G.chainExponent (Function.update (Function.uncurry (colChain y a b₁)) q₀ 0))
          (colSign k S y a b₁)
        else 0 := by
  rw [G.weightedChainOp_update_single_eq_sum_columns S cond q₀ y m
    (fun a b => (b = b₁ ∧ InOpenArc a b β) ∧ Φ (Function.uncurry (colChain y a b)))
    (fun a b hab h => by
      rw [hcond, show (EmptyRectB.ofCols y a b hab h).rect.chain = Function.uncurry (colChain y a b)
        from funext fun q => RectB.chain_apply _ q]
      refine and_congr_left fun _ => and_congr_left fun _ =>
        ⟨fun h' => y.injective (h'.trans hy.symm), fun h' => ?_⟩
      show y b = α
      rw [h', hy])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b₁ (fun b _ hb => if_neg fun h => hb h.2.2.1.1)
    (fun h => absurd (Finset.mem_univ b₁) h)]
  by_cases h : a ≠ b₁ ∧ (∀ i, InOpenArc a b₁ i → ¬ InOpenArc (y a) (y b₁) (y i)) ∧
      InOpenArc a b₁ β ∧ Φ (Function.uncurry (colChain y a b₁))
  · rw [if_pos h, if_pos ⟨h.1, h.2.1, ⟨rfl, h.2.2.1⟩, h.2.2.2⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1.2, h'.2.2.2⟩]

/-- The count of the empty rectangles with a point `(β, α)` as their lower right corner and with
2-chains satisfying `Φ`, on a generator whose state has its point of the horizontal circle `α` on
the vertical circle `a₁`: at most one rectangle. -/
theorem weightedChainOp_single_of_right_bottom (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    {cond : RectB n → Prop} [DecidablePred cond] (q₀ : Fin n × Fin n) {β α : Fin n}
    {Φ : (Fin n × Fin n → ℤ) → Prop} [DecidablePred Φ]
    (hcond : ∀ r : RectB n, cond r ↔ (r.right = β ∧ r.bottom = α) ∧ Φ r.chain)
    {y : Equiv.Perm (Fin n)} {a₁ : Fin n} (hy : y a₁ = α) (m : Fin n → ℕ) :
    G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) cond
        (fun r => Function.update r.chain q₀ 0) (Finsupp.single (y, m) 1) =
      if a₁ ≠ β ∧ (∀ i, InOpenArc a₁ β i → ¬ InOpenArc (y a₁) (y β) (y i)) ∧
          Φ (Function.uncurry (colChain y a₁ β))
        then Finsupp.single (y * Equiv.swap a₁ β,
          m + G.chainExponent (Function.update (Function.uncurry (colChain y a₁ β)) q₀ 0))
          (colSign k S y a₁ β)
        else 0 := by
  rw [G.weightedChainOp_update_single_eq_sum_columns S cond q₀ y m
    (fun a b => (a = a₁ ∧ b = β) ∧ Φ (Function.uncurry (colChain y a b)))
    (fun a b hab h => by
      rw [hcond, show (EmptyRectB.ofCols y a b hab h).rect.chain = Function.uncurry (colChain y a b)
        from funext fun q => RectB.chain_apply _ q]
      refine and_congr_left fun _ => ?_
      rw [and_comm]
      refine and_congr_left fun _ => ⟨fun h' => y.injective (h'.trans hy.symm), fun h' => ?_⟩
      show y a = α
      rw [h', hy])]
  rw [Finset.sum_eq_single a₁
    (fun a _ ha => Finset.sum_eq_zero fun b _ => if_neg fun h => ha h.2.2.1.1)
    (fun h => absurd (Finset.mem_univ a₁) h),
    Finset.sum_eq_single β (fun b _ hb => if_neg fun h => hb h.2.2.1.2)
    (fun h => absurd (Finset.mem_univ β) h)]
  by_cases h : a₁ ≠ β ∧ (∀ i, InOpenArc a₁ β i → ¬ InOpenArc (y a₁) (y β) (y i)) ∧
      Φ (Function.uncurry (colChain y a₁ β))
  · rw [if_pos h, if_pos ⟨h.1, h.2.1, ⟨rfl, rfl⟩, h.2.2⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.2⟩]

variable {G : Diagram n} {G' : Diagram (n + 1)} {j c : Fin n} {p rO rX : Fin (n + 1)}

variable (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
  (hp : (p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p)
  (hO : ∀ i, G'.O (p.succAbove i) = splitRow j rO (G.O i))
  (hOp : G'.O p = rX)

include hr hp hO hOp in
/-- **The rectangles away from the block.**  On the image of the section, the signed count of the
empty rectangles of the stabilized diagram that contain none of the four cells around the point
`(c.succ, j.succ)`, the variable of the new column not being recorded, is the signed count of
the empty rectangles of the original diagram that do not contain the cell `(c, j)`. -/
theorem weightedChainOp_stabEmbed_of_outside {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignRestriction c.succ j.succ S S')
    {cond : RectB (n + 1) → Prop} [DecidablePred cond]
    (hcond : ∀ r : RectB (n + 1), cond r ↔ (r.chain (c.castSucc, j.succ) = 0 ∧
      r.chain (c.succ, j.succ) = 0 ∧ r.chain (c.castSucc, j.castSucc) = 0 ∧
      r.chain (c.succ, j.castSucc) = 0))
    (u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond
        (fun r => Function.update r.chain (p, G'.O p) 0) (stabEmbed k p c j u) =
      stabEmbed k p c j (G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k))
        (fun r => r.chain (c, j) = 0) RectB.chain u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single g t =>
    obtain ⟨x, m⟩ := g
    rw [single_eq_smul_single_one, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hβ : ((c.castSucc : Fin (n + 1)) : ℕ) + 1 = (c.succ : Fin (n + 1)) := by simp
    have hα : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by simp
    rw [stabEmbed_single,
      G'.weightedChainOp_single_eq_sum_columns S' cond _ (insertPoint c.succ j.succ x)
        (Fin.insertNth p 0 m)
        (fun a b => colChain (insertPoint c.succ j.succ x) a b c.castSucc j.succ = 0 ∧
          colChain (insertPoint c.succ j.succ x) a b c.succ j.succ = 0 ∧
          colChain (insertPoint c.succ j.succ x) a b c.castSucc j.castSucc = 0 ∧
          colChain (insertPoint c.succ j.succ x) a b c.succ j.castSucc = 0)
        (fun a b => Function.update
          (Function.uncurry (colChain (insertPoint c.succ j.succ x) a b)) (p, G'.O p) 0)
        (fun a b hab h => by
          rw [hcond, show (EmptyRectB.ofCols _ a b hab h).rect.chain = _ from
            funext fun q => RectB.chain_apply _ q]
          rfl)
        (fun a b hab h => by
          rw [show (EmptyRectB.ofCols _ a b hab h).rect.chain = _ from
            funext fun q => RectB.chain_apply _ q]
          rfl),
      G.weightedChainOp_single_eq_sum_columns S (fun r => r.chain (c, j) = 0) RectB.chain x m
        (fun a b => colChain x a b c j = 0) (fun a b => Function.uncurry (colChain x a b))
        (fun a b hab h => by rw [RectB.chain_apply]; rfl)
        (fun a b hab h => funext fun q => RectB.chain_apply _ q),
      map_sum, Fin.sum_univ_succAbove _ c.succ]
    -- no rectangle leaving the point
    have hleft : ∀ b' : Fin (n + 1), ¬ (c.succ ≠ b' ∧
        (∀ i, InOpenArc c.succ b' i → ¬ InOpenArc (insertPoint c.succ j.succ x c.succ)
          (insertPoint c.succ j.succ x b') (insertPoint c.succ j.succ x i)) ∧
        colChain (insertPoint c.succ j.succ x) c.succ b' c.castSucc j.succ = 0 ∧
        colChain (insertPoint c.succ j.succ x) c.succ b' c.succ j.succ = 0 ∧
        colChain (insertPoint c.succ j.succ x) c.succ b' c.castSucc j.castSucc = 0 ∧
        colChain (insertPoint c.succ j.succ x) c.succ b' c.succ j.castSucc = 0) := by
      rintro b' ⟨hne, -, -, h2, -, -⟩
      have hne' : j.succ ≠ insertPoint c.succ j.succ x b' := fun e =>
        hne ((insertPoint c.succ j.succ x).injective
          ((insertPoint_apply_self c.succ j.succ x).trans e))
      have h3 : arcInd c.succ b' c.succ = 1 :=
        if_pos (by simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *; omega)
      have h4 : arcInd j.succ (insertPoint c.succ j.succ x b') j.succ = 1 :=
        if_pos (by simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *; omega)
      rw [colChain, insertPoint_apply_self, h3, h4] at h2
      exact absurd h2 (by norm_num)
    have hright : ∀ a' : Fin (n + 1), ¬ (a' ≠ c.succ ∧
        (∀ i, InOpenArc a' c.succ i → ¬ InOpenArc (insertPoint c.succ j.succ x a')
          (insertPoint c.succ j.succ x c.succ) (insertPoint c.succ j.succ x i)) ∧
        colChain (insertPoint c.succ j.succ x) a' c.succ c.castSucc j.succ = 0 ∧
        colChain (insertPoint c.succ j.succ x) a' c.succ c.succ j.succ = 0 ∧
        colChain (insertPoint c.succ j.succ x) a' c.succ c.castSucc j.castSucc = 0 ∧
        colChain (insertPoint c.succ j.succ x) a' c.succ c.succ j.castSucc = 0) := by
      rintro a' ⟨hne, -, -, -, h3, -⟩
      have hne' : insertPoint c.succ j.succ x a' ≠ j.succ := fun e =>
        hne ((insertPoint c.succ j.succ x).injective
          (e.trans (insertPoint_apply_self c.succ j.succ x).symm))
      have h4 : arcInd a' c.succ c.castSucc = 1 :=
        if_pos (by simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *; omega)
      have h5 : arcInd (insertPoint c.succ j.succ x a') j.succ j.castSucc = 1 :=
        if_pos (by simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *; omega)
      rw [colChain, insertPoint_apply_self, h4, h5] at h3
      exact absurd h3 (by norm_num)
    rw [Finset.sum_eq_zero (fun b' _ => if_neg (hleft b')), zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Fin.sum_univ_succAbove _ c.succ, if_neg (hright _), zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    -- the four cells of the block lie over the cell `(c, j)`
    have hcell : ∀ {i' r' : Fin (n + 1)}, (i' = c.castSucc ∨ i' = c.succ) →
        (r' = j.castSucc ∨ r' = j.succ) →
        colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b) i' r' =
          colChain x a b c j := by
      intro i' r' hi' hr'
      refine colChain_insertPoint x a b ?_ ?_
      · rcases hi' with rfl | rfl
        · exact Or.inl (Fin.succAbove_succ_self c).symm
        · exact Or.inr ⟨rfl, rfl⟩
      · rcases hr' with rfl | rfl
        · exact Or.inl (Fin.succAbove_succ_self j).symm
        · exact Or.inr ⟨rfl, rfl⟩
    have hin : colChain x a b c j = 0 ↔ ¬ (InArc a b c ∧ InArc (x a) (x b) j) := by
      unfold colChain arcInd
      split_ifs <;> simp_all
    have hcond' : (c.succ.succAbove a ≠ c.succ.succAbove b ∧
        (∀ i, InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) i →
          ¬ InOpenArc (insertPoint c.succ j.succ x (c.succ.succAbove a))
            (insertPoint c.succ j.succ x (c.succ.succAbove b))
            (insertPoint c.succ j.succ x i)) ∧
        colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
          c.castSucc j.succ = 0 ∧
        colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
          c.succ j.succ = 0 ∧
        colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
          c.castSucc j.castSucc = 0 ∧
        colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
          c.succ j.castSucc = 0) ↔
        (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          colChain x a b c j = 0) := by
      rw [hcell (Or.inl rfl) (Or.inr rfl), hcell (Or.inr rfl) (Or.inr rfl),
        hcell (Or.inl rfl) (Or.inl rfl), hcell (Or.inr rfl) (Or.inl rfl),
        Fin.succAbove_right_injective.ne_iff]
      have he := emptyAt_insertPoint (c := c) (j := j) (x := x) (a := a) (b := b)
      unfold EmptyAt at he
      rw [he, hin]
      tauto
    by_cases hcd : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        colChain x a b c j = 0
    · have hcd' := hcond'.2 hcd
      rw [if_pos hcd, if_pos hcd', stabEmbed_single]
      have h0 : colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) (c.succ.succAbove b)
          p (G'.O p) = 0 := by
        rw [colChain_insertPoint_newO hr hp hOp, hcd.2.2]
      rw [Function.update_eq_self_iff.2 h0.symm,
        chainExponent_insertPoint hr hp hO hOp x a b hcd.2.2, ← insertPoint_mul_swap,
        ← Fin.insertNth_add, add_zero, hS.colSign_eq k x hcd.1 hcd.2.1 hcd'.2.1]
    · rw [if_neg hcd, if_neg (fun h => hcd (hcond'.1 h)), map_zero]

include hr hp hO in
/-- The exponents recorded along the three rectangles through the centre of the block, the
variable of the new column left out, add up to the exponents of the rectangle of the original
diagram through the split cell. -/
theorem chainExponent_update_three (x : Equiv.Perm (Fin n)) {a b : Fin n}
    (hβ : InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) c.succ)
    (hα : InOpenArc (insertPoint c.succ j.succ x (c.succ.succAbove a))
      (insertPoint c.succ j.succ x (c.succ.succAbove b)) j.succ) :
    G'.chainExponent (Function.update (Function.uncurry
          (colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a) c.succ)) (p, G'.O p) 0) +
        G'.chainExponent (Function.update (Function.uncurry
          (colChain (insertPoint c.succ j.succ x * Equiv.swap (c.succ.succAbove a) c.succ)
            (c.succ.succAbove a) (c.succ.succAbove b))) (p, G'.O p) 0) +
        G'.chainExponent (Function.update (Function.uncurry
          (colChain (insertPoint c.succ j.succ x * Equiv.swap (c.succ.succAbove a) c.succ *
            Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b)) c.succ (c.succ.succAbove b)))
          (p, G'.O p) 0) =
      Fin.insertNth p 0 (G.chainExponent (Function.uncurry (colChain x a b))) := by
  funext i'
  simp only [Pi.add_apply, chainExponent]
  induction i' using Fin.succAboveCases p with
  | x => simp
  | p i =>
    have hne : (p.succAbove i, G'.O (p.succAbove i)) ≠ (p, G'.O p) := fun e =>
      Fin.succAbove_ne p i (congrArg Prod.fst e)
    rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne,
      Fin.insertNth_apply_succAbove, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      Function.uncurry_apply_pair]
    change _ = (colChain x a b i (G.O i)).toNat
    rw [← Int.toNat_add (colChain_nonneg _ _ _ _ _) (colChain_nonneg _ _ _ _ _),
      ← Int.toNat_add (add_nonneg (colChain_nonneg _ _ _ _ _) (colChain_nonneg _ _ _ _ _))
        (colChain_nonneg _ _ _ _ _),
      colChain_three (insertPoint_apply_self _ _ _) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
        hβ hα, colChain_insertPoint_O hr hp hO]

include hr hp hO in
/-- **The rectangles through the block, first form.**  On the image of the section, the
composite of the signed counts of the empty rectangles of the stabilized diagram with the point
`(c.succ, j.succ)` as upper right corner, then inside the lower side, then as upper left corner,
the variable of the new column not being recorded, is the opposite of the signed count of the
empty rectangles of the original diagram that contain the cell `(c, j)`. -/
theorem weightedChainOp_three_stabEmbed {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignRestrictionThrough c.succ j.succ S S')
    {cond₀ cond₁ cond₂ : RectB (n + 1) → Prop} [DecidablePred cond₀] [DecidablePred cond₁]
    [DecidablePred cond₂]
    (h₀ : ∀ r : RectB (n + 1), cond₀ r ↔ r.right = c.succ ∧ r.top = j.succ)
    (h₁ : ∀ r : RectB (n + 1), cond₁ r ↔ r.bottom = j.succ ∧ InOpenArc r.left r.right c.succ)
    (h₂ : ∀ r : RectB (n + 1), cond₂ r ↔ r.left = c.succ ∧ r.top = j.succ)
    (u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₂
        (fun r => Function.update r.chain (p, G'.O p) 0)
      (G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₁
        (fun r => Function.update r.chain (p, G'.O p) 0)
      (G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₀
        (fun r => Function.update r.chain (p, G'.O p) 0) (stabEmbed k p c j u))) =
      -stabEmbed k p c j (G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k))
        (fun r => r.chain (c, j) = 1) RectB.chain u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero, neg_zero]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, neg_add]
  | single g t =>
    obtain ⟨x, m⟩ := g
    rw [single_eq_smul_single_one, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
      ← smul_neg]
    congr 1
    have hXβ := insertPoint_apply_self c.succ j.succ x
    rw [stabEmbed_single, G'.weightedChainOp_three_single S' p h₀ h₁ h₂ hXβ,
      G.weightedChainOp_single_eq_sum_columns S (fun r => r.chain (c, j) = 1) RectB.chain x m
        (fun a b => colChain x a b c j = 1) (fun a b => Function.uncurry (colChain x a b))
        (fun a b hab h => by rw [RectB.chain_apply]; rfl)
        (fun a b hab h => funext fun q => RectB.chain_apply _ q),
      map_sum, ← Finset.sum_neg_distrib, Fin.sum_univ_succAbove _ c.succ,
      Finset.sum_eq_zero (fun b' _ => if_neg fun h => h.1.1 rfl), zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, ← Finset.sum_neg_distrib, Fin.sum_univ_succAbove _ c.succ,
      if_neg (fun h => h.2.1.2.2.ne_right rfl), zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    have haβ : c.succ.succAbove a ≠ c.succ := Fin.succAbove_ne _ _
    have hbβ : c.succ.succAbove b ≠ c.succ := Fin.succAbove_ne _ _
    have hthree := emptyAt_three_iff (x := insertPoint c.succ j.succ x) hXβ haβ hbβ
    have hins := inOpenArc_insertPoint_iff (c := c) (j := j) (x := x) (a := a) (b := b)
    have hin : colChain x a b c j = 1 ↔ InArc a b c ∧ InArc (x a) (x b) j := by
      unfold colChain arcInd
      split_ifs <;> simp_all
    by_cases hD : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        colChain x a b c j = 1
    · rw [if_pos hD]
      obtain ⟨hab, he, hc1⟩ := hD
      have h3 := hins.2 ⟨he, hin.1 hc1⟩
      obtain ⟨he₀, hβ, he₁, he₂⟩ := hthree.2 h3
      have hab' : c.succ.succAbove a ≠ c.succ.succAbove b := Fin.succAbove_right_injective.ne hab
      split_ifs with h1
      · rw [stabEmbed_single, ← Finsupp.single_neg, hS.colSign_mul k x hab he he₀ he₁ he₂,
          mul_assoc, mul_assoc, ← mul_assoc (Equiv.swap _ _),
          swap_mul_swap_mul_swap_of_ne haβ hbβ hab', ← insertPoint_mul_swap, add_assoc,
          add_assoc, ← add_assoc (G'.chainExponent _),
          chainExponent_update_three hr hp hO x hβ h3.2.1, ← Fin.insertNth_add, add_zero]
      · exact (h1 ⟨⟨haβ, he₀⟩, ⟨hab', he₁, hβ⟩, ⟨hbβ.symm, he₂⟩⟩).elim
    · rw [if_neg hD, map_zero, neg_zero]
      split_ifs with h1
      · obtain ⟨⟨-, he₀⟩, ⟨hab', he₁, hβ⟩, ⟨-, he₂⟩⟩ := h1
        have h3 := hins.1 (hthree.1 ⟨he₀, hβ, he₁, he₂⟩)
        exact (hD ⟨fun e => hab' (by rw [e]), h3.1, hin.2 h3.2⟩).elim
      · rfl

include hr hp hO in
/-- The exponents recorded along the three rectangles of the state with the inserted point that
make up a rectangle of the old state through the split square, the variable of the new column
left out: the exponents of the old rectangle, moved along `p.succAbove`. -/
theorem chainExponent_three_insertPoint' (x : Equiv.Perm (Fin n)) {a b : Fin n}
    (hβ : InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) c.succ)
    (hα : InOpenArc (insertPoint c.succ j.succ x (c.succ.succAbove a))
      (insertPoint c.succ j.succ x (c.succ.succAbove b)) j.succ) (m : Fin n → ℕ) :
    (Fin.insertNth p 0 m : Fin (n + 1) → ℕ) +
        G'.chainExponent (Function.update (Function.uncurry
          (colChain (insertPoint c.succ j.succ x) c.succ (c.succ.succAbove b))) (p, G'.O p) 0) +
        G'.chainExponent (Function.update (Function.uncurry
          (colChain (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b))
            (c.succ.succAbove a) (c.succ.succAbove b))) (p, G'.O p) 0) +
        G'.chainExponent (Function.update (Function.uncurry
          (colChain (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b) *
            Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b))
            (c.succ.succAbove a) c.succ)) (p, G'.O p) 0) =
      Fin.insertNth p 0 (m + G.chainExponent (Function.uncurry (colChain x a b))) := by
  have h3 := colChain_three' (x := insertPoint c.succ j.succ x) (β := c.succ) (α := j.succ)
    (c := c.succ.succAbove b) (r := c.succ.succAbove a) (insertPoint_apply_self _ _ _)
    (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) hβ hα
  have hnn : ∀ (y : Equiv.Perm (Fin (n + 1))) (u v i r : Fin (n + 1)), 0 ≤ colChain y u v i r := by
    intro y u v i r
    unfold colChain arcInd
    split_ifs <;> simp
  funext i'
  simp only [Pi.add_apply, chainExponent]
  induction i' using Fin.succAboveCases p with
  | x =>
    simp only [Function.update_self, Fin.insertNth_apply_same, Int.toNat_zero, add_zero]
  | p i =>
    have hne : (p.succAbove i, G'.O (p.succAbove i)) ≠ (p, G'.O p) := fun h =>
      Fin.succAbove_ne p i (congrArg Prod.fst h)
    rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne,
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, Pi.add_apply, chainExponent,
      Function.uncurry_apply_pair, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      Function.uncurry_apply_pair, ← colChain_insertPoint_O hr hp hO x a b i,
      ← h3 (p.succAbove i) (G'.O (p.succAbove i))]
    have e₁ := hnn (insertPoint c.succ j.succ x) c.succ (c.succ.succAbove b) (p.succAbove i)
      (G'.O (p.succAbove i))
    have e₂ := hnn (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b))
      (c.succ.succAbove a) (c.succ.succAbove b) (p.succAbove i) (G'.O (p.succAbove i))
    have e₃ := hnn (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b) *
      Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b)) (c.succ.succAbove a) c.succ
      (p.succAbove i) (G'.O (p.succAbove i))
    omega

include hr hp hO in
/-- **The rectangles through the block, second form, with conditions on the 2-chains.**  As
`Grid.Diagram.weightedChainOp_three_stabEmbed'`, the three counts restricted by conditions on the
2-chains that together amount to a condition on the rectangle of the original diagram. -/
theorem weightedChainOp_three_stabEmbed'_of_add {S : EmptyRectB n → ℤˣ}
    {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignRestrictionThrough' c.succ j.succ S S')
    {cond₀ cond₁ cond₂ : RectB (n + 1) → Prop} [DecidablePred cond₀] [DecidablePred cond₁]
    [DecidablePred cond₂]
    {Φ₀ Φ₁ Φ₂ : (Fin (n + 1) × Fin (n + 1) → ℤ) → Prop} {Φ : (Fin n × Fin n → ℤ) → Prop}
    [DecidablePred Φ₀] [DecidablePred Φ₁] [DecidablePred Φ₂] [DecidablePred Φ]
    (hΦ : ∀ (x : Equiv.Perm (Fin n)) (a b : Fin n) (r₀ r₁ r₂ : RectB (n + 1)),
      r₀.left = c.succ ∧ r₀.bottom = j.succ →
      r₁.top = j.succ ∧ InOpenArc r₁.left r₁.right c.succ →
      r₂.right = c.succ ∧ r₂.bottom = j.succ →
      r₀.chain + r₁.chain + r₂.chain = Function.uncurry (colChain (insertPoint c.succ j.succ x)
        (c.succ.succAbove a) (c.succ.succAbove b)) →
      (Φ₀ r₀.chain ∧ Φ₁ r₁.chain ∧ Φ₂ r₂.chain ↔ Φ (Function.uncurry (colChain x a b))))
    (h₀ : ∀ r : RectB (n + 1), cond₀ r ↔ (r.left = c.succ ∧ r.bottom = j.succ) ∧ Φ₀ r.chain)
    (h₁ : ∀ r : RectB (n + 1),
      cond₁ r ↔ (r.top = j.succ ∧ InOpenArc r.left r.right c.succ) ∧ Φ₁ r.chain)
    (h₂ : ∀ r : RectB (n + 1), cond₂ r ↔ (r.right = c.succ ∧ r.bottom = j.succ) ∧ Φ₂ r.chain)
    (u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₂
        (fun r => Function.update r.chain (p, G'.O p) 0)
      (G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₁
        (fun r => Function.update r.chain (p, G'.O p) 0)
      (G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₀
        (fun r => Function.update r.chain (p, G'.O p) 0) (stabEmbed k p c j u))) =
      -stabEmbed k p c j (G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k))
        (fun r => r.chain (c, j) = 1 ∧ Φ r.chain) RectB.chain u) := by

  have hsm : ∀ (g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) (s : k),
      (Finsupp.single g s : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k) =
        s • Finsupp.single g 1 := fun g s => by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero, neg_zero]
  | add u₁ u₂ h₁' h₂' => simp only [map_add, h₁', h₂', neg_add]
  | single g t =>
    obtain ⟨x, m⟩ := g
    have ht : (Finsupp.single (x, m) t : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) =
        t • Finsupp.single (x, m) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [ht]
    simp only [map_smul]
    rw [← smul_neg]
    congr 1
    rw [stabEmbed_single,
      weightedChainOp_single_of_left_bottom G' S' (p, G'.O p) h₀ (insertPoint_apply_self _ _ _),
      G.weightedChainOp_single_eq_sum_columns S (fun r => r.chain (c, j) = 1 ∧ Φ r.chain)
        RectB.chain x m
        (fun a b => colChain x a b c j = 1 ∧ Φ (Function.uncurry (colChain x a b)))
        (fun a b => Function.uncurry (colChain x a b))
        (fun a b hab h => by
          rw [show (EmptyRectB.ofCols x a b hab h).rect.chain = Function.uncurry (colChain x a b)
            from funext fun q => RectB.chain_apply _ q]
          rfl)
        (fun a b hab h => funext fun q => RectB.chain_apply _ q)]
    simp only [map_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Fin.sum_univ_succAbove _ c.succ,
      if_neg (fun h => h.1 rfl), map_zero, map_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    have key := fun a => emptyAt_three_insertPoint_iff' (c := c) (j := j) x a b
    unfold EmptyAt at key
    -- the three rectangles and the rectangle of the original diagram
    have hΦ' : ∀ a, (c.succ ≠ c.succ.succAbove b ∧
          EmptyAt (insertPoint c.succ j.succ x) c.succ (c.succ.succAbove b)) →
        (c.succ.succAbove a ≠ c.succ.succAbove b ∧
          EmptyAt (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b))
            (c.succ.succAbove a) (c.succ.succAbove b) ∧
          InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) c.succ) →
        (c.succ.succAbove a ≠ c.succ ∧
          EmptyAt (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b) *
            Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b)) (c.succ.succAbove a) c.succ) →
        (Φ₀ (Function.uncurry
            (colChain (insertPoint c.succ j.succ x) c.succ (c.succ.succAbove b))) ∧
          Φ₁ (Function.uncurry
            (colChain (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b))
              (c.succ.succAbove a) (c.succ.succAbove b))) ∧
          Φ₂ (Function.uncurry
            (colChain (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b) *
              Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b)) (c.succ.succAbove a) c.succ)) ↔
          Φ (Function.uncurry (colChain x a b))) := by
      intro a e₀ e₁ e₂
      obtain ⟨hab, he, hch⟩ := (key a).1 ⟨e₀, e₁, e₂⟩
      obtain ⟨hβ, hα, -⟩ := inOpenArc_insertPoint_iff.2
        ⟨he, (colChain_eq_one_iff x a b c j).1 hch⟩
      have hu : ∀ (y : Equiv.Perm (Fin (n + 1))) (u v : Fin (n + 1)) (hne : u ≠ v)
          (h : EmptyAt y u v), (EmptyRectB.ofCols y u v hne h).rect.chain =
            Function.uncurry (colChain y u v) :=
        fun y u v hne h => funext fun q => RectB.chain_apply _ q
      rw [← hu _ _ _ e₀.1 e₀.2, ← hu _ _ _ e₁.1 e₁.2.1, ← hu _ _ _ e₂.1 e₂.2]
      refine hΦ x a b _ _ _ ⟨rfl, insertPoint_apply_self _ _ _⟩ ⟨?_, e₁.2.2⟩ ⟨rfl, ?_⟩ ?_
      · show (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b))
          (c.succ.succAbove b) = j.succ
        rw [mul_swap_apply_right, insertPoint_apply_self]
      · show (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b) *
          Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b)) (c.succ.succAbove a) = j.succ
        rw [mul_swap_apply_left, mul_swap_apply_right, insertPoint_apply_self]
      · rw [hu, hu, hu]
        exact funext fun q => colChain_three' (insertPoint_apply_self _ _ _)
          (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) hβ hα q.1 q.2
    have hy₁ : (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b))
        (c.succ.succAbove b) = j.succ := by
      rw [mul_swap_apply_right, insertPoint_apply_self]
    split_ifs with hA
    · rw [hsm, map_smul, map_smul,
        weightedChainOp_single_of_top G' S' (p, G'.O p) h₁ hy₁]
      simp only [map_sum]
      rw [Fin.sum_univ_succAbove _ c.succ, if_neg (fun h => h.2.2.1.ne_left rfl), map_zero,
        zero_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hy₂ : (insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b) *
          Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b)) (c.succ.succAbove a) =
          j.succ := by
        rw [mul_swap_apply_left, hy₁]
      by_cases hR : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          colChain x a b c j = 1 ∧ Φ (Function.uncurry (colChain x a b))
      · obtain ⟨-, hB', hC'⟩ := (key a).2 ⟨hR.1, hR.2.1, hR.2.2.1⟩
        obtain ⟨-, hΦB, hΦC⟩ := (hΦ' a ⟨hA.1, hA.2.1⟩ hB' hC').2 hR.2.2.2
        have hB := And.intro hB'.1 (And.intro hB'.2.1 (And.intro hB'.2.2 hΦB))
        have hC := And.intro hC'.1 (And.intro hC'.2 hΦC)
        obtain ⟨hβ, hα, -⟩ := inOpenArc_insertPoint_iff.2
          ⟨hR.2.1, (colChain_eq_one_iff x a b c j).1 hR.2.2.1⟩
        rw [if_pos hB, hsm, map_smul,
          weightedChainOp_single_of_right_bottom G' S' (p, G'.O p) h₂ hy₂, if_pos hC,
          if_pos hR, stabEmbed_single, Finsupp.smul_single, Finsupp.smul_single,
          ← Finsupp.single_neg]
        congr 1
        · refine Prod.ext ?_ ?_
          · have h3 := swap_mul_swap_mul_swap_of_ne (c := c.succ.succAbove b) (β := c.succ)
              (r := c.succ.succAbove a) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
              (Ne.symm hB.1)
            show insertPoint c.succ j.succ x * Equiv.swap c.succ (c.succ.succAbove b) *
              Equiv.swap (c.succ.succAbove a) (c.succ.succAbove b) *
              Equiv.swap (c.succ.succAbove a) c.succ =
                insertPoint c.succ j.succ (x * Equiv.swap a b)
            rw [insertPoint_mul_swap, mul_assoc, mul_assoc, ← mul_assoc (Equiv.swap c.succ _),
              Equiv.swap_comm c.succ (c.succ.succAbove b),
              Equiv.swap_comm (c.succ.succAbove a) (c.succ.succAbove b),
              Equiv.swap_comm (c.succ.succAbove a) c.succ, h3]
          · exact chainExponent_three_insertPoint' hr hp hO x hβ hα m
        · rw [colSign_ofCols k S x a b hR.1 hR.2.1,
            colSign_ofCols k S' _ _ _ hA.1 hA.2.1, colSign_ofCols k S' _ _ _ hB.1 hB.2.1,
            colSign_ofCols k S' _ _ _ hC.1 hC.2.1,
            hS (EmptyRectB.ofCols x a b hR.1 hR.2.1) (EmptyRectB.ofCols _ _ _ hA.1 hA.2.1)
              (EmptyRectB.ofCols _ _ _ hB.1 hB.2.1) (EmptyRectB.ofCols _ _ _ hC.1 hC.2.1)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl]
          simp only [smul_eq_mul, Units.val_neg, Units.val_mul, Int.cast_neg, Int.cast_mul,
            neg_neg, mul_assoc]
      · rw [if_neg hR, map_zero, neg_zero]
        split_ifs with hB
        · rw [hsm, map_smul,
            weightedChainOp_single_of_right_bottom G' S' (p, G'.O p) h₂ hy₂]
          split_ifs with hC
          · have hB' := And.intro hB.1 (And.intro hB.2.1 hB.2.2.1)
            obtain ⟨r1, r2, r3⟩ := (key a).1 ⟨⟨hA.1, hA.2.1⟩, hB', hC.1, hC.2.1⟩
            exact absurd ⟨r1, r2, r3, (hΦ' a ⟨hA.1, hA.2.1⟩ hB' ⟨hC.1, hC.2.1⟩).1
              ⟨hA.2.2, hB.2.2.2, hC.2.2⟩⟩ hR
          · rw [smul_zero, smul_zero]
        · rw [map_zero, smul_zero]
    · rw [map_zero, map_zero]
      symm
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (fun hR => hA ?_), map_zero]
      obtain ⟨e₀, e₁, e₂⟩ := (key a).2 ⟨hR.1, hR.2.1, hR.2.2.1⟩
      exact ⟨e₀.1, e₀.2, ((hΦ' a e₀ e₁ e₂).2 hR.2.2.2).1⟩

include hr hp hO in
/-- **The rectangles through the block, second form.**  On the image of the section, the
composite of the signed counts of the empty rectangles of the stabilized diagram with the point
`(c.succ, j.succ)` as lower left corner, then inside the upper side, then as lower right corner,
the variable of the new column not being recorded, is the opposite of the signed count of the
empty rectangles of the original diagram that contain the cell `(c, j)`. -/
theorem weightedChainOp_three_stabEmbed' {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignRestrictionThrough' c.succ j.succ S S')
    {cond₀ cond₁ cond₂ : RectB (n + 1) → Prop} [DecidablePred cond₀] [DecidablePred cond₁]
    [DecidablePred cond₂]
    (h₀ : ∀ r : RectB (n + 1), cond₀ r ↔ r.left = c.succ ∧ r.bottom = j.succ)
    (h₁ : ∀ r : RectB (n + 1), cond₁ r ↔ r.top = j.succ ∧ InOpenArc r.left r.right c.succ)
    (h₂ : ∀ r : RectB (n + 1), cond₂ r ↔ r.right = c.succ ∧ r.bottom = j.succ)
    (u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₂
        (fun r => Function.update r.chain (p, G'.O p) 0)
      (G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₁
        (fun r => Function.update r.chain (p, G'.O p) 0)
      (G'.weightedChainOp k ∅ (fun r => (((S' r : ℤˣ) : ℤ) : k)) cond₀
        (fun r => Function.update r.chain (p, G'.O p) 0) (stabEmbed k p c j u))) =
      -stabEmbed k p c j (G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k))
        (fun r => r.chain (c, j) = 1) RectB.chain u) := by
  have h := weightedChainOp_three_stabEmbed'_of_add (Φ₀ := fun _ => True) (Φ₁ := fun _ => True)
    (Φ₂ := fun _ => True) (Φ := fun _ => True) hr hp hO hS (fun _ _ _ _ _ _ _ _ _ _ => by simp)
    (fun r => (h₀ r).trans (iff_of_eq (and_true _)).symm)
    (fun r => (h₁ r).trans (iff_of_eq (and_true _)).symm)
    (fun r => (h₂ r).trans (iff_of_eq (and_true _)).symm) u
  simpa only [and_true] using h

omit hr hp hO hOp

/-- **The count of all empty rectangles inside a stabilization, first pattern.**  For signs of
the original diagram given by those of the stabilized diagram, the section carries the signed
count of all empty rectangles of the original diagram to the signed count of the empty
rectangles of the stabilized diagram away from the block minus the composite of the counts of
the rectangles that contain only the empty cell of the block, then only the `O` of the new
column and the old `X`, then only the `X` of the new column. -/
theorem StabX.stabOp_comp_stabEmbed_of_blockOne (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (hS₁ : IsSignRestrictionThrough (G.X.symm j).succ j.succ S S')
    (hS₂ : IsSignRestrictionThrough' (G.X.symm j).succ j.succ S S') :
    (G'.stabOp k S' p (p.succAbove (G.X.symm j)) 0 -
        G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 1, 0, 0) ∘ₗ
          G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 0, 1, 0) ∘ₗ
            G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 0, 1)) ∘ₗ
        stabEmbed k p (G.X.symm j) j =
      stabEmbed k p (G.X.symm j) j ∘ₗ G.rectOp k S ∅ := by
  have hu : (((G.X.symm j).castSucc : Fin (n + 1)) : ℕ) + 1 =
      ((G.X.symm j).succ : Fin (n + 1)) := by simp
  have hg : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by simp
  have hp := h.val_add_one_eq_or
  have hr := h.rows
  have hO := h.O_succAbove
  have hOp := h.O_new
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, G.rectOp_empty_eq_add S (G.X.symm j) j, LinearMap.add_apply, map_add,
    sub_eq_add_neg]
  unfold stabOp
  obtain ⟨hX₁, hX₂, ⟨rfl, hO'⟩ | ⟨rfl, hO'⟩⟩ := hB
  · congr 1
    · refine weightedChainOp_stabEmbed_of_outside hr hp hO hOp hS (fun r => ?_) u
      rw [show (0 : ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) from rfl]
      simp only [kindOf, Prod.mk.injEq, hO', hX₂, Fin.succAbove_succ_self]
      tauto
    · rw [neg_eq_iff_eq_neg]
      refine weightedChainOp_three_stabEmbed hr hp hO hS₁ (fun r => ?_) (fun r => ?_)
        (fun r => ?_) u
      · rw [← r.chain_sw_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₂, Fin.succAbove_succ_self]
        tauto
      · rw [← r.chain_north_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₂, Fin.succAbove_succ_self]
        tauto
      · rw [← r.chain_se_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₂, Fin.succAbove_succ_self]
        tauto
  · congr 1
    · refine weightedChainOp_stabEmbed_of_outside hr hp hO hOp hS (fun r => ?_) u
      rw [show (0 : ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) from rfl]
      simp only [kindOf, Prod.mk.injEq, hO', hX₁, Fin.succAbove_castSucc_self]
      tauto
    · rw [neg_eq_iff_eq_neg]
      refine weightedChainOp_three_stabEmbed' hr hp hO hS₂ (fun r => ?_) (fun r => ?_)
        (fun r => ?_) u
      · rw [← r.chain_ne_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₁, Fin.succAbove_castSucc_self]
        tauto
      · rw [← r.chain_south_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₁, Fin.succAbove_castSucc_self]
        tauto
      · rw [← r.chain_nw_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₁, Fin.succAbove_castSucc_self]
        tauto

/-- **The count of all empty rectangles inside a stabilization, second pattern.**  For signs of
the original diagram given by those of the stabilized diagram, the section carries the signed
count of all empty rectangles of the original diagram to the signed count of the empty
rectangles of the stabilized diagram away from the block minus the composite of the counts of
the rectangles that contain only the `X` of the new column, then only the `O` of the new column
and the old `X`, then only the empty cell of the block. -/
theorem StabX.stabOp_comp_stabEmbed_of_blockTwo (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignRestriction (G.X.symm j).succ j.succ S S')
    (hS₁ : IsSignRestrictionThrough (G.X.symm j).succ j.succ S S')
    (hS₂ : IsSignRestrictionThrough' (G.X.symm j).succ j.succ S S') :
    (G'.stabOp k S' p (p.succAbove (G.X.symm j)) 0 -
        G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 0, 1) ∘ₗ
          G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 0, 1, 0) ∘ₗ
            G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 1, 0, 0)) ∘ₗ
        stabEmbed k p (G.X.symm j) j =
      stabEmbed k p (G.X.symm j) j ∘ₗ G.rectOp k S ∅ := by
  have hu : (((G.X.symm j).castSucc : Fin (n + 1)) : ℕ) + 1 =
      ((G.X.symm j).succ : Fin (n + 1)) := by simp
  have hg : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : Fin (n + 1)) := by simp
  have hp := h.val_add_one_eq_or
  have hr := h.rows
  have hO := h.O_succAbove
  have hOp := h.O_new
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, G.rectOp_empty_eq_add S (G.X.symm j) j, LinearMap.add_apply, map_add,
    sub_eq_add_neg]
  unfold stabOp
  obtain ⟨hX₁, hX₂, ⟨rfl, hO'⟩ | ⟨rfl, hO'⟩⟩ := hB
  · congr 1
    · refine weightedChainOp_stabEmbed_of_outside hr hp hO hOp hS (fun r => ?_) u
      rw [show (0 : ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) from rfl]
      simp only [kindOf, Prod.mk.injEq, hO', hX₁, Fin.succAbove_castSucc_self]
      tauto
    · rw [neg_eq_iff_eq_neg]
      refine weightedChainOp_three_stabEmbed hr hp hO hS₁ (fun r => ?_) (fun r => ?_)
        (fun r => ?_) u
      · rw [← r.chain_sw_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₁, Fin.succAbove_castSucc_self]
        tauto
      · rw [← r.chain_north_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₁, Fin.succAbove_castSucc_self]
        tauto
      · rw [← r.chain_se_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₁, Fin.succAbove_castSucc_self]
        tauto
  · congr 1
    · refine weightedChainOp_stabEmbed_of_outside hr hp hO hOp hS (fun r => ?_) u
      rw [show (0 : ℤ × ℤ × ℤ × ℤ) = (0, 0, 0, 0) from rfl]
      simp only [kindOf, Prod.mk.injEq, hO', hX₂, Fin.succAbove_succ_self]
      tauto
    · rw [neg_eq_iff_eq_neg]
      refine weightedChainOp_three_stabEmbed' hr hp hO hS₂ (fun r => ?_) (fun r => ?_)
        (fun r => ?_) u
      · rw [← r.chain_ne_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₂, Fin.succAbove_succ_self]
        tauto
      · rw [← r.chain_south_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₂, Fin.succAbove_succ_self]
        tauto
      · rw [← r.chain_nw_iff hu hg]
        simp only [kindOf, Prod.mk.injEq, hO', hX₂, Fin.succAbove_succ_self]
        tauto

end Diagram

end Grid
