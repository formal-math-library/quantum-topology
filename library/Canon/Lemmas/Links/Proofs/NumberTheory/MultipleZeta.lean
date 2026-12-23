import Canon.NumberTheory.MultipleZeta.Basic
import Canon.Other.Proofs.FiniteType.Associator.MultipleZeta

/-!
# Multiple zeta values in two versions

The multiple zeta value `ζ(s₁, …, s_k)` is a sum over the strictly increasing tuples of `k`
positive integers. In `multipleZeta` the tuples are order embeddings, in
`Canon.FiniteType.multipleZeta` they are strictly monotone functions; the values are equal.

## Main results

* `Published.Links.multipleZeta_eq`: the two functions are equal.
-/

namespace Published.Links

/-- Order embeddings of `Fin n` into the positive integers are the strictly increasing tuples. -/
def orderEmbeddingEquiv (n : ℕ) : (Fin n ↪o ℕ+) ≃ Canon.FiniteType.IncreasingTuple n where
  toFun k := ⟨k, k.strictMono⟩
  invFun k := OrderEmbedding.ofStrictMono k.1 k.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- The multiple zeta values `multipleZeta` and `Canon.FiniteType.multipleZeta` are equal, at every
list of exponents. -/
theorem multipleZeta_eq : multipleZeta = Canon.FiniteType.multipleZeta :=
  funext fun s => (orderEmbeddingEquiv s.length).tsum_eq
    fun k : Canon.FiniteType.IncreasingTuple s.length => ∏ i, (((k.1 i : ℕ) : ℝ) ^ s[i.1])⁻¹

end Published.Links
