import Canon.QuantumGroup.ClusterRealisation.UniversalRMatrix

/-!
# The Cartan factor conjugates `D_n ⊗ D_n`

## Main results

* `FurtherTheory.ClusterRealisation.cartanFactor_eq_adjoinedUnit`: the element that is the function
  `q ^ (∑ c i j H i ⊗ H' j)` of the logarithms is the adjoined one.
* `FurtherTheory.ClusterRealisation.cartanFactor_mul_ofCompletion`: the Cartan factor passes an
  element of `D_n ⊗ D_n` at the price of `Ad_𝒦`.
-/

namespace FurtherTheory.ClusterRealisation

open QuantumGroup.ClusterRealisation

variable {n : ℕ} {k : Type*} [Field k] (v : kˣ)

/-- The Cartan factor is the element adjoined to the completion. -/
theorem cartanFactor_eq_adjoinedUnit : cartanFactor (n := n) v = adjoinedUnit v := by
  unfold cartanFactor
  split_ifs with h
  · obtain ⟨ψ, -⟩ := (nonempty_unique_cartanUnit v h.1 h.2).some.default.2
    exact congrArg Subtype.val ((nonempty_unique_cartanUnit v h.1 h.2).some.uniq
      ⟨_, ψ, Algebra.subset_adjoin (.inr (.inl rfl)), ψ.apply_adjoinedUnit v h.2 _⟩).symm
  · rfl

/-- `𝒦 x = Ad_𝒦(x) 𝒦` for `x` in `D_n ⊗ D_n`. -/
theorem cartanFactor_mul_ofCompletion (x : DoubleTorus k v n) :
    (cartanFactor v).val * ofCompletion v (toCompletion v x) =
      ofCompletion v (toCompletion v (adCartan v x)) * (cartanFactor v).val := by
  rw [cartanFactor_eq_adjoinedUnit, adjoinedUnit_mul_ofCompletion]

end FurtherTheory.ClusterRealisation
