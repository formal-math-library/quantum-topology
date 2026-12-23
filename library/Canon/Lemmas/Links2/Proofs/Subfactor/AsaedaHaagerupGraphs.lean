/-
The eigenvalue and the weights of the Asaeda–Haagerup graphs.
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Graphs
import Canon.Published2.AsaedaHaagerup.FourGraphs

/-!
# The weights of the Asaeda–Haagerup graphs

The proofs keep the Perron–Frobenius weights of the two graphs of the Asaeda–Haagerup pair in tables
over `ℤ[√17]`, as four times the weights, without a power of the eigenvalue. The eigenvalue and the
weights are the official ones.

## Main results

* `Published2.Links.AsaedaHaagerup.beta_eq`: the eigenvalue.
* `Published2.Links.AsaedaHaagerup.weight_inl`: the table of the first graph.
* `Published2.Links.AsaedaHaagerup.weight_inr`: the table of the second graph.
-/

open Subfactor.AsaedaHaagerup

namespace Published2.Links.AsaedaHaagerup

/-- **The eigenvalue** is the official one. -/
theorem beta_eq : Published2.AsaedaHaagerup.beta = β :=
  rfl

/-- The root of `17` in terms of the eigenvalue. -/
theorem sqrt_seventeen_eq : √17 = 2 * β ^ 2 - 5 := by
  rw [pow_two, β_mul_self]
  ring

/-- **The table of the first graph** gives four times the official weights, up to a factor `β` at
the vertices of the second colour. -/
theorem weight_inl (v : Fin 15) :
    4 * Published2.AsaedaHaagerup.weight (.inl v) =
      if startTable v = true then toReal (weightTable v) else β * toReal (weightTable v) := by
  fin_cases v <;>
    simp [Published2.AsaedaHaagerup.weight, startTable, weightTable, toReal_apply,
      sqrt_seventeen_eq, beta_eq] <;>
    ring

/-- **The table of the second graph** gives four times the official weights, up to the factors `β`
and `β ^ 2` at the vertices of the two colours. -/
theorem weight_inr (w : Fin 12) :
    4 * Published2.AsaedaHaagerup.weight (.inr w) =
      if dualStartTable w = true then β * toReal (dualWeightTable w)
        else β ^ 2 * toReal (dualWeightTable w) := by
  have h : β ^ 4 = 5 * β ^ 2 - 2 := by
    have h2 : √17 ^ 2 = (17 : ℝ) := Real.sq_sqrt (by norm_num)
    rw [sqrt_seventeen_eq] at h2
    linear_combination h2 / 4
  fin_cases w <;>
    simp [Published2.AsaedaHaagerup.weight, dualStartTable, dualWeightTable, toReal_apply,
      sqrt_seventeen_eq, beta_eq] <;>
    first
      | ring1
      | linear_combination 2 * h
      | linear_combination -2 * h
      | linear_combination -4 * h

end Published2.Links.AsaedaHaagerup
