/-
The invariants of the resolved conifold by the formula of Faber and Pandharipande.
-/
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.StatementNotions.GromovWitten.OneEdge

/-!
# The integral over the virtual class, as it is evaluated by Faber and Pandharipande

Faber and Pandharipande write `C(g,d)` for the integral of the Euler class of `R¹π_* f^*N` over the
virtual class of the stable maps of genus `g` and degree `d` to the line.  On p.15 they express it
as a sum over the graphs of the maps that a torus fixes, for every action of the torus, and compute
it with one action for which only the graphs with one edge count.

## Main results

* `StatementNotions.GromovWitten.conifoldInvariant_eq_localisation`: **`N_{g,d}` is their sum**.
* `StatementNotions.GromovWitten.gwInvariant_eq_localisation`: so is the invariant of the threefold.
-/

open Finset GromovWitten

namespace StatementNotions.GromovWitten

/-- **The integral over the virtual class**, as Faber and Pandharipande evaluate it on p.15: the
invariant `N_{g,d}` is `d ^ (2 g - 3) ∑ b_h b_k`, the sum over `h + k = g`, where `b_h` is the
integral of `ψ ^ (2 h - 2) λ_h` over `M̄_{h,1}` and `b_0 = 1`. -/
theorem conifoldInvariant_eq_localisation (g : ℕ) {d : ℕ} (hd : 0 < d) :
    conifoldInvariant g d = (d : ℚ) ^ (2 * (g : ℤ) - 3) *
      ∑ p ∈ antidiagonal g, topLambdaIntegral p.1 * topLambdaIntegral p.2 :=
  conifoldInvariant_eq_sum (hasHodgeNumbers g) hd

/-- **The equivariant invariant of the threefold** is the same number. -/
theorem gwInvariant_eq_localisation (g : ℕ) {d : ℕ} (hd : 0 < d) :
    resolvedConifold.gwInvariant g (conifoldClass d) = ((d : ℚ) ^ (2 * (g : ℤ) - 3) *
      ∑ p ∈ antidiagonal g, topLambdaIntegral p.1 * topLambdaIntegral p.2 : ℚ) := by
  rw [← conifoldInvariant_eq_localisation g hd, ratCast_conifoldInvariant (hasHodgeNumbers g) hd]

end StatementNotions.GromovWitten
