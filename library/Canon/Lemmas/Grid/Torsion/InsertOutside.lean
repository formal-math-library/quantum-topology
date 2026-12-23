/-
Counts of rectangles between states with an inserted point, for arbitrary conditions on the
2-chains.
-/
import Canon.Lemmas.Grid.StabilizationThrough
import Canon.Lemmas.Grid.Torsion.Collapse

/-!
# Rectangles between states with an inserted point

Let the `O`s of `G'` be those of `G` with a new column `p` and a new row next to the lattice
point `(c.succ, j.succ)`; no assumption is made on the `X`s.  On the states through that point
a count of rectangles with a condition on their 2-chains, the variable of the new column not
recorded, has as its part staying among these states the count of `G` with the corresponding
condition, provided this one excludes the square `(c, j)`.

## Main results

* `Grid.Diagram.filter_weightedChainOp_stabEmbed`
* `Grid.Diagram.stabProj_weightedChainOp_stabEmbed`
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ} {G : Diagram n} {G' : Diagram (n + 1)} {j c : Fin n} {p rO rX : Fin (n + 1)}

variable (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc))
  (hp : (p : ℕ) + 1 = (p.succAbove c : ℕ) ∨ (p.succAbove c : ℕ) + 1 = p)
  (hO : ∀ i, G'.O (p.succAbove i) = splitRow j rO (G.O i))
  (hOp : G'.O p = rX)
  {P : (Fin (n + 1) × Fin (n + 1) → ℤ) → Prop} [DecidablePred P]
  {Q : (Fin n × Fin n → ℤ) → Prop} [DecidablePred Q]
  (hPQ : ∀ x a b, colChain x a b c j = 0 →
    (P (Function.uncurry (colChain (insertPoint c.succ j.succ x)
        (c.succ.succAbove a) (c.succ.succAbove b))) ↔ Q (Function.uncurry (colChain x a b))))
  (hQ : ∀ x a b, Q (Function.uncurry (colChain x a b)) → colChain x a b c j = 0)

include hr hp hO hOp hPQ hQ in
/-- **Rectangles between states through the inserted point.**  The part among the states through
the point of a count with a condition on the 2-chains is the corresponding count of the old
grid. -/
theorem filter_weightedChainOp_stabEmbed (u : Gens n) :
    Finsupp.filter
        (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = j.succ)
        (G'.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => P r.chain)
          (fun r => Function.update r.chain (p, G'.O p) 0) (stabEmbed (ZMod 2) p c j u)) =
      stabEmbed (ZMod 2) p c j
        (G.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => Q r.chain) RectB.chain u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.filter_zero]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, Finsupp.filter_add, h₁, h₂]
  | single g t =>
    obtain ⟨x, m⟩ := g
    rw [single_eq_smul_single_one, map_smul, map_smul, map_smul, map_smul, Finsupp.filter_smul]
    congr 1
    have h1 : ∀ N, (fun _ : EmptyRectB N => (1 : ZMod 2)) =
        fun r => ((((fun _ => 1 : EmptyRectB N → ℤˣ) r : ℤˣ) : ℤ) : ZMod 2) := fun N => by simp
    have hchain : ∀ {N : ℕ} (y : Equiv.Perm (Fin N)) (a b : Fin N) (hab : a ≠ b)
        (h : EmptyAt y a b), (EmptyRectB.ofCols y a b hab h).rect.chain =
          Function.uncurry (colChain y a b) :=
      fun y a b hab h => funext fun q => RectB.chain_apply _ q
    rw [stabEmbed_single, h1, h1,
      G'.weightedChainOp_update_single_eq_sum_columns (fun _ => 1) _ _
        (insertPoint c.succ j.succ x) _
        (fun a b => P (Function.uncurry (colChain (insertPoint c.succ j.succ x) a b)))
        (fun a b hab h => by rw [hchain _ a b hab h]),
      G.weightedChainOp_single_eq_sum_columns (fun _ => 1) (fun r => Q r.chain) RectB.chain x m
        (fun a b => Q (Function.uncurry (colChain x a b)))
        (fun a b => Function.uncurry (colChain x a b))
        (fun a b hab h => by rw [hchain _ a b hab h]) (fun a b hab h => hchain _ a b hab h),
      Finsupp.filter_sum, map_sum, Fin.sum_univ_succAbove _ c.succ, Finsupp.filter_sum]
    rw [Finset.sum_eq_zero, zero_add]
    swap
    · intro b' _
      split_ifs with h
      · exact Finsupp.filter_single_of_neg _
          (insertPoint_mul_swap_left_apply_ne _ _ _ (Ne.symm h.1))
      · exact Finsupp.filter_zero _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.filter_sum, map_sum, Fin.sum_univ_succAbove _ c.succ]
    rw [show ∀ y z w : Gens (n + 1), y = 0 → z = w → y + z = w from
      fun y z w hy hz => by rw [hy, hz, zero_add]]
    · split_ifs with h
      · exact Finsupp.filter_single_of_neg _ (insertPoint_mul_swap_right_apply_ne _ _ _ h.1)
      · exact Finsupp.filter_zero _
    refine Finset.sum_congr rfl fun b _ => ?_
    have he := emptyAt_insertPoint (c := c) (j := j) (x := x) (a := a) (b := b)
    unfold EmptyAt at he
    have hin : colChain x a b c j = 0 ↔ ¬ (InArc a b c ∧ InArc (x a) (x b) j) := by
      unfold colChain arcInd
      split_ifs <;> simp_all
    simp only [he, Fin.succAbove_right_injective.ne_iff]
    by_cases hcd : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        Q (Function.uncurry (colChain x a b))
    · have h0 := hQ x a b hcd.2.2
      rw [if_pos hcd, if_pos ⟨hcd.1, ⟨hcd.2.1, hin.1 h0⟩, (hPQ x a b h0).2 hcd.2.2⟩,
        stabEmbed_single, Function.update_eq_self_iff.2
          (show (0 : ℤ) = Function.uncurry (colChain (insertPoint c.succ j.succ x)
            (c.succ.succAbove a) (c.succ.succAbove b)) (p, G'.O p) by
            rw [Function.uncurry_apply_pair, colChain_insertPoint_newO hr hp hOp, h0]),
        chainExponent_insertPoint hr hp hO hOp x a b h0, ← insertPoint_mul_swap,
        ← Fin.insertNth_add, add_zero]
      refine (Finsupp.filter_single_of_pos
        (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = j.succ)
        (insertPoint_apply_self _ _ _)).trans ?_
      congr 1
      simp [colSign_ofCols _ _ x a b hcd.1 hcd.2.1,
        colSign_ofCols _ _ (insertPoint c.succ j.succ x) _ _
          (Fin.succAbove_right_injective.ne hcd.1)
          ((emptyAt_insertPoint).2 ⟨hcd.2.1, hin.1 h0⟩)]
    · rw [if_neg hcd, if_neg, map_zero, Finsupp.filter_zero]
      exact fun h => hcd ⟨h.1, h.2.1.1, (hPQ x a b (hin.2 h.2.1.2)).1 h.2.2⟩

include hr hp hO hOp hPQ hQ in
/-- The projection of the count on an included chain is the count of the old grid, for any
choice of the column whose variable takes that of the new column. -/
theorem stabProj_weightedChainOp_stabEmbed (q : Fin n) (u : Gens n) :
    stabProj (ZMod 2) p c j q
        (G'.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => P r.chain)
          (fun r => Function.update r.chain (p, G'.O p) 0) (stabEmbed (ZMod 2) p c j u)) =
      G.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => Q r.chain) RectB.chain u := by
  set w := G'.weightedChainOp (ZMod 2) ∅ (fun _ => 1) (fun r => P r.chain)
    (fun r => Function.update r.chain (p, G'.O p) 0) (stabEmbed (ZMod 2) p c j u)
  rw [← Finsupp.filter_add_filter_not w
      (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) => g.1 c.succ = j.succ), map_add,
    filter_weightedChainOp_stabEmbed hr hp hO hOp hPQ hQ u, stabProj_stabEmbed,
    stabProj_eq_zero_of_mem_pointComplement, add_zero]
  rw [pointComplement, Finsupp.mem_supported]
  intro g hg
  rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
  exact hg.2

end Diagram

end Grid
