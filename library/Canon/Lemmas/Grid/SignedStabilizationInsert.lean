/-
The signed rectangle count of a stabilized grid diagram on the grid states through the centre of
the block.
-/
import Canon.Lemmas.Grid.SignedColumnExpansion
import Canon.Lemmas.Grid.StabilizationInsert

/-!
# The destabilized grid inside a stabilized grid, with signs

A stabilization of a grid diagram `G` of grid number `n` splits the row `j` and inserts a column
`p` next to the column `c` of the `X` of that row; the grid states of the new diagram `G'`
through the point `(c.succ, j.succ)` are the states of `G` with that point inserted
(`Canon.Lemmas.Grid.StabilizationInsert`).  Let `S` give a sign to every empty rectangle of the
grid of size `n` and `S'` to every empty rectangle of the grid of size `n + 1`.

* `Grid.IsSignRestriction v h S S'`: the signs `S` are the signs `S'` of the rectangles between
  states through the point `(v, h)` with sides on the old circles.
* `Grid.Diagram.filter_signedCountOp_stabEmbed`: for such signs, on the generators through the
  centre of the block, the part of the signed rectangle count of `G'` that stays among them is
  the signed rectangle count of `G`.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The signs `S` of the empty rectangles of the grid of size `n` are the restriction of the
signs `S'` of the grid of size `n + 1` along the insertion of the point `(v, h)`: an empty
rectangle of the small grid has the sign of the empty rectangle of the large grid, if there is
one, that starts at the state with the point inserted and has its sides on the corresponding
vertical circles. -/
def IsSignRestriction (v h : Fin (n + 1)) (S : EmptyRectB n → ℤˣ) (S' : EmptyRectB (n + 1) → ℤˣ) :
    Prop :=
  ∀ (r : EmptyRectB n) (r' : EmptyRectB (n + 1)), r'.src = insertPoint v h r.src →
    r'.rect.left = v.succAbove r.rect.left → r'.rect.right = v.succAbove r.rect.right →
    S r = S' r'

/-- For signs restricted along the insertion of a point, the values of the signs by columns
agree on the rectangles that are empty in both grids. -/
theorem IsSignRestriction.colSign_eq {v h : Fin (n + 1)} {S : EmptyRectB n → ℤˣ}
    {S' : EmptyRectB (n + 1) → ℤˣ} (hS : IsSignRestriction v h S S') (k : Type*) [Ring k]
    (x : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) (he : EmptyAt x a b)
    (he' : EmptyAt (insertPoint v h x) (v.succAbove a) (v.succAbove b)) :
    colSign k S' (insertPoint v h x) (v.succAbove a) (v.succAbove b) = colSign k S x a b := by
  rw [colSign_ofCols k S x a b hab he,
    colSign_ofCols k S' _ _ _ (Fin.succAbove_right_injective.ne hab) he',
    hS (EmptyRectB.ofCols x a b hab he)
      (EmptyRectB.ofCols _ _ _ (Fin.succAbove_right_injective.ne hab) he') rfl rfl rfl]

namespace Diagram

section Operator

variable {k : Type*} [CommRing k]

/-- The 2-chain of the empty rectangle from `x` with columns `a` and `b`. -/
private theorem chain_ofCols_eq' (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (h : EmptyAt x a b) :
    (EmptyRectB.ofCols x a b hab h).rect.chain = Function.uncurry (colChain x a b) :=
  funext fun q => RectB.chain_apply _ q

/-- The value of a signed counting operator on a generator, as a sum over the columns of the
left and right sides of the rectangles. -/
theorem signedCountOp_single_eq_sum_columns (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (v : Fin n → ℤ) (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (t : k) :
    G.signedCountOp k S Z v (Finsupp.single (x, m) t) =
      t • ∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          G.ChainCond Z v (Function.uncurry (colChain x a b)) then
        Finsupp.single (x * Equiv.swap a b,
          m + G.chainExponent (Function.uncurry (colChain x a b))) (colSign k S x a b)
      else 0 := by
  rw [signedCountOp, Finsupp.linearCombination_single]
  congr 1
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine EmptyRectB.sum_filter_src x (fun r => G.ChainCond Z v r.rect.chain)
    (fun r => Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain)
      (((S r : ℤˣ) : ℤ) : k))
    (fun a b => G.ChainCond Z v (Function.uncurry (colChain x a b)))
    (fun a b => Finsupp.single (x * Equiv.swap a b,
      m + G.chainExponent (Function.uncurry (colChain x a b))) (colSign k S x a b)) ?_ ?_
  · intro a b hab h
    rw [chain_ofCols_eq']
  · intro a b hab h
    rw [chain_ofCols_eq', colSign_ofCols k S x a b hab h]
    rfl

variable {G : Diagram n} {G' : Diagram (n + 1)} {j c : Fin n} {p rO rX : Fin (n + 1)}

variable (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
  (hc : G.X c = j)
  (hp : (p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p)
  (hO : ∀ i, G'.O (p.succAbove i) = splitRow j rO (G.O i))
  (hX : ∀ i, G'.X (p.succAbove i) = splitRow j rX (G.X i))
  (hOp : G'.O p = rX) (hXp : G'.X p = rO)

include hr hc hp hO hX hOp hXp in
/-- **The destabilized grid inside the stabilized one, with signs.**  Let `G'` be a
stabilization of `G` in which the new column `p` stands next to the column `c` of the `X` of the
split row `j`, and let the signs `S` of the small grid be the restriction of the signs `S'` of
the large one.  On a generator of `G'` whose state passes through the centre `(c.succ, j.succ)`
of the block and in which the variable of the new column does not occur, the part of the signed
count of the empty rectangles without `X` (and without the `O`s of the columns in `Z'`) that
ends at such generators is the signed count of the empty rectangles of `G` without `X` (and
without the `O`s of the old columns in `Z'`). -/
theorem filter_signedCountOp_stabEmbed {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hS : IsSignRestriction c.succ j.succ S S') (Z : Finset (Fin n))
    (Z' : Finset (Fin (n + 1))) (hZ : ∀ i, p.succAbove i ∈ Z' ↔ i ∈ Z)
    (u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    Finsupp.filter
        (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = j.succ)
        (G'.signedCountOp k S' Z' 0 (stabEmbed k p c j u)) =
      stabEmbed k p c j (G.signedCountOp k S Z 0 u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.filter_zero]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, Finsupp.filter_add, h₁, h₂]
  | single g t =>
    obtain ⟨x, m⟩ := g
    rw [stabEmbed_single, signedCountOp_single_eq_sum_columns,
      signedCountOp_single_eq_sum_columns, Finsupp.filter_smul, map_smul, Finsupp.filter_sum,
      map_sum, Fin.sum_univ_succAbove _ c.succ]
    congr 1
    have hleft : ∀ b' : Fin (n + 1), Finsupp.filter
        (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = j.succ)
        (if c.succ ≠ b' ∧ (∀ i, InOpenArc c.succ b' i →
            ¬ InOpenArc (insertPoint c.succ j.succ x c.succ) (insertPoint c.succ j.succ x b')
              (insertPoint c.succ j.succ x i)) ∧
            G'.ChainCond Z' 0 (Function.uncurry (colChain (insertPoint c.succ j.succ x)
              c.succ b')) then
          Finsupp.single (insertPoint c.succ j.succ x * Equiv.swap c.succ b',
            (Fin.insertNth p 0 m : Fin (n + 1) → ℕ) + G'.chainExponent (Function.uncurry
              (colChain (insertPoint c.succ j.succ x) c.succ b')))
            (colSign k S' (insertPoint c.succ j.succ x) c.succ b')
        else 0) = 0 := by
      intro b'
      split_ifs with h
      · exact Finsupp.filter_single_of_neg _
          (insertPoint_mul_swap_left_apply_ne _ _ _ (Ne.symm h.1))
      · exact Finsupp.filter_zero _
    have hright : ∀ a' : Fin (n + 1), Finsupp.filter
        (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = j.succ)
        (if a' ≠ c.succ ∧ (∀ i, InOpenArc a' c.succ i →
            ¬ InOpenArc (insertPoint c.succ j.succ x a') (insertPoint c.succ j.succ x c.succ)
              (insertPoint c.succ j.succ x i)) ∧
            G'.ChainCond Z' 0 (Function.uncurry (colChain (insertPoint c.succ j.succ x)
              a' c.succ)) then
          Finsupp.single (insertPoint c.succ j.succ x * Equiv.swap a' c.succ,
            (Fin.insertNth p 0 m : Fin (n + 1) → ℕ) + G'.chainExponent (Function.uncurry
              (colChain (insertPoint c.succ j.succ x) a' c.succ)))
            (colSign k S' (insertPoint c.succ j.succ x) a' c.succ)
        else 0) = 0 := by
      intro a'
      split_ifs with h
      · exact Finsupp.filter_single_of_neg _
          (insertPoint_mul_swap_right_apply_ne _ _ _ h.1)
      · exact Finsupp.filter_zero _
    rw [Finsupp.filter_sum, Finset.sum_eq_zero (fun b' _ => hleft b'), zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.filter_sum, map_sum, Fin.sum_univ_succAbove _ c.succ, hright, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcond : (c.succ.succAbove a ≠ c.succ.succAbove b ∧
        (∀ i, InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) i →
          ¬ InOpenArc (insertPoint c.succ j.succ x (c.succ.succAbove a))
            (insertPoint c.succ j.succ x (c.succ.succAbove b))
            (insertPoint c.succ j.succ x i)) ∧
        G'.ChainCond Z' 0 (Function.uncurry (colChain (insertPoint c.succ j.succ x)
          (c.succ.succAbove a) (c.succ.succAbove b)))) ↔
        (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          G.ChainCond Z 0 (Function.uncurry (colChain x a b))) := by
      rw [chainCond_insertPoint hr hp hO hX hOp hXp x a b hc Z Z' hZ,
        Fin.succAbove_right_injective.ne_iff]
      have he := emptyAt_insertPoint (c := c) (j := j) (x := x) (a := a) (b := b)
      unfold EmptyAt at he
      rw [he]
      refine and_congr_right fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      have h0 : colChain x a b c j = 0 := by
        have := congr_fun h.2.1 c
        rwa [Function.uncurry_apply_pair, hc] at this
      intro hin
      simp only [colChain, arcInd, if_pos hin.1, if_pos hin.2] at h0
      exact absurd h0 (by norm_num)
    by_cases hcd : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        G.ChainCond Z 0 (Function.uncurry (colChain x a b))
    · have hcd' := hcond.2 hcd
      rw [if_pos hcd, if_pos hcd', stabEmbed_single]
      have h0 : colChain x a b c j = 0 := by
        have := congr_fun hcd.2.2.1 c
        rwa [Function.uncurry_apply_pair, hc] at this
      rw [chainExponent_insertPoint hr hp hO hOp x a b h0, ← insertPoint_mul_swap,
        ← Fin.insertNth_add, add_zero, hS.colSign_eq k x hcd.1 hcd.2.1 hcd'.2.1]
      exact Finsupp.filter_single_of_pos _ (insertPoint_apply_self _ _ _)
    · rw [if_neg hcd, if_neg (fun h => hcd (hcond.1 h)), map_zero, Finsupp.filter_zero]

end Operator

end Diagram

end Grid
