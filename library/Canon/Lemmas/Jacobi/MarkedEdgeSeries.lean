/-
A marked edge of an open diagram stands for the series of diagrams with legs along the edge.
-/
import Canon.Jacobi.MarkedOpenDiagram

/-!
# The mark of an edge as a series of diagrams

An edge marked by a power series `c₀ + c₁ x + c₂ x² + ⋯` stands for `c₀` times the edge without
legs, plus `c₁` times the edge with one leg, and so on, whatever the marks of the other edges are.

## Main results

* `Jacobi.MarkedOpenDiagram.expand_eq_sum_monomial`
-/

open Finset PowerSeries

noncomputable section

namespace Jacobi.MarkedOpenDiagram

/-- **What a marked edge stands for**: if the edge `e` of a `Jacobi.MarkedOpenDiagram` is marked by
`∑ cₙ xⁿ`, the diagram stands for the sum over `n` of `cₙ` times the diagram whose edge `e` is
marked by `xⁿ`, that is, has `n` legs on the side of the mark. In degree `d` only `n ≤ d` counts. -/
theorem expand_eq_sum_monomial {k : Type*} [CommRing k] (M : MarkedOpenDiagram k) (e : M.E)
    (d : ℕ) : (M.expand : ℕ → OpenSpace k) d = ∑ n ∈ range (d + 1), coeff n (M.series e) •
      (({ M with series := Function.update M.series e (X ^ n) } : MarkedOpenDiagram k).expand :
        ℕ → OpenSpace k) d := by
  have h : ∀ n : ℕ, (({ M with series := Function.update M.series e (X ^ n) } :
      MarkedOpenDiagram k).expand : ℕ → OpenSpace k) d =
      ∑ m ∈ (Fintype.piFinset fun _ : M.E => range (d + 1)) with
        Fintype.card M.V / 2 + ∑ e, m e = d,
        (∏ e', coeff (m e') (Function.update M.series e (X ^ n) e')) • M.term m := fun _ => rfl
  simp only [h, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_smul]
  congr 1
  have hm' : m e ∈ range (d + 1) := Fintype.mem_piFinset.1 (mem_filter.1 hm).1 e
  have hc : ∀ n : ℕ, ∏ e' ∈ {e}ᶜ, coeff (m e') (Function.update M.series e (X ^ n) e') =
      ∏ e' ∈ {e}ᶜ, coeff (m e') (M.series e') := fun n => prod_congr rfl fun e' he => by
    rw [Function.update_of_ne (by simpa using he)]
  simp only [Fintype.prod_eq_mul_prod_compl (M := k) e, hc, Function.update_self, coeff_X_pow,
    ← mul_assoc, ← sum_mul]
  rw [sum_eq_single_of_mem _ hm' fun n _ hn => by rw [if_neg hn.symm, mul_zero], if_pos rfl,
    mul_one]

end Jacobi.MarkedOpenDiagram
