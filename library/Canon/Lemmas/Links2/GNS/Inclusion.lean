/-
First lemma on the operators from the L²-space of a subalgebra.
-/
import Canon.Published2.L2Inclusion

/-!
# The operators from the `L²`-space of a subalgebra

The operator of an element `x` sends the class of `n` to the class of `f(n) x`.
-/

namespace Published2.TracialState

variable {N M : Type*} [Ring N] [StarRing N] [Algebra ℂ N] [StarModule ℂ N]
  [Ring M] [StarRing M] [Algebra ℂ M] [StarModule ℂ M]

@[simp]
theorem vectorMap_toL2 {σ : TracialState N} {τ : TracialState M} (f : N →⋆ₐ[ℂ] M)
    (h : ∀ n, τ (f n) = σ n) (x : M) (n : N) :
    vectorMap f h x (σ.toL2 n) = τ.toL2 (f n * x) := by
  simp [vectorMap]

end Published2.TracialState
