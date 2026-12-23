import Canon.Lemmas.Links.ToricCode.LinkBoundary
import Canon.Published.ToricCode.ErrorHistory
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Boundaries of error histories

The boundary modulo 2 of an error history on the space-time lattice is computed slice by slice: it
is the set of the detection events of the record that the history causes.

## Main result

* `Published.ToricCode.linkBoundary_errorHistory`: the boundary of an error history.
-/

namespace Published.ToricCode

variable {Q : SourceTargetQuiver} [Fintype Q.I₀] [Fintype Q.I₁] [DecidableEq Q.I₀] {T : ℕ}

/-- A sum over the rounds that picks the round after a time. -/
theorem sum_castSucc_eq (g : Fin T → ZMod 2) (t : Fin (T + 1)) :
    ∑ k, (if k.castSucc = t then g k else 0) = (Fin.snoc g 0 : Fin (T + 1) → ZMod 2) t := by
  induction t using Fin.lastCases with
  | last => simp [Fin.castSucc_ne_last]
  | cast j => simp

/-- A sum over the rounds that picks the round before a time. -/
theorem sum_succ_eq (g : Fin T → ZMod 2) (t : Fin (T + 1)) :
    ∑ k, (if k.succ = t then g k else 0) = (Fin.cons 0 g : Fin (T + 1) → ZMod 2) t := by
  induction t using Fin.cases with
  | zero => simp
  | succ j => simp

/-- The boundary of an error history at a site at the time `t` is the sum of the boundary of the
errors of the qubits at this time and of the wrong measurements of the check just after and just
before. -/
theorem linkBoundary_errorHistory_apply (h : Fin T → Q.I₁ → ZMod 2) (f : Fin T → Q.I₀ → ZMod 2)
    (x : Q.I₀) (t : Fin (T + 1)) :
    linkBoundary (spacetimeLattice Q T) (errorHistory h f) (x, t) =
      (Fin.snoc (fun k => linkBoundary Q (h k) x + f k x) 0 : Fin (T + 1) → ZMod 2) t +
        (Fin.cons 0 fun k => f k x : Fin (T + 1) → ZMod 2) t := by
  rw [← sum_castSucc_eq, ← sum_succ_eq, linkBoundary_apply, Fintype.sum_prod_type_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [errorHistory, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, id]
  rw [linkBoundary_apply]
  by_cases h1 : k.castSucc = t <;> by_cases h2 : k.succ = t <;>
    simp [h1, h2, mul_add, Finset.sum_add_distrib, add_assoc]

/-- The boundary of an error history is the set of the detection events of the record in which each
round shows the boundary of the errors of the qubits so far, with the wrong measurements of the
round flipped, and the final round the boundary of all errors. -/
theorem linkBoundary_errorHistory (h : Fin T → Q.I₁ → ZMod 2) (f : Fin T → Q.I₀ → ZMod 2) :
    linkBoundary (spacetimeLattice Q T) (errorHistory h f) =
      detectionEvents (fun t => linkBoundary Q (∑ s ∈ Finset.Iic t, h s) + f t,
        linkBoundary Q (∑ s, h s)) := by
  ext ⟨x, t⟩
  rw [linkBoundary_errorHistory_apply, detectionEvents]
  obtain _ | n := T
  · obtain rfl : t = 0 := Fin.fin_one_eq_zero t
    simp [Fin.snoc]
  · induction t using Fin.lastCases with
    | last =>
      have h1 : Finset.Iic (Fin.last n) = Finset.univ := by ext; simp [Fin.le_last]
      rw [← Fin.succ_last, Fin.cons_succ, Fin.succ_last, Fin.snoc_last, zero_add]
      change _ = (Fin.snoc _ _ : Fin (n + 2) → Q.I₀ → ZMod 2) (Fin.last (n + 1)) x -
        (Fin.cons _ _ : Fin (n + 2) → Q.I₀ → ZMod 2) (Fin.last n).succ x
      rw [Fin.snoc_last, Fin.cons_succ]
      simp [h1]
    | cast j =>
      induction j using Fin.cases with
      | zero =>
        have h1 : Finset.Iic (0 : Fin (n + 1)) = {0} := by ext; simp
        simp [h1]
      | succ i =>
        have h1 : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
          ext j
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
            Fin.val_succ, Fin.val_castSucc]
          omega
        have h2 : i.succ ∉ Finset.Iic i.castSucc := by simp [Fin.le_iff_val_le_val]
        simp only [Fin.snoc_castSucc]
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, h1, Finset.sum_insert h2, map_add]
        simp only [Pi.add_apply]
        linear_combination f i.castSucc x * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

end Published.ToricCode
