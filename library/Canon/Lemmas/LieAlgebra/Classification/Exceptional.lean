/-
The quartic trace identity of the Lie algebras of exceptional type.
-/
import Canon.Lemmas.LieAlgebra.Classification.ExceptionalE6
import Canon.Lemmas.LieAlgebra.Classification.ExceptionalE7
import Canon.Lemmas.LieAlgebra.Classification.ExceptionalE8
import Canon.Lemmas.LieAlgebra.Classification.ExceptionalF4
import Canon.Lemmas.LieAlgebra.Classification.ExceptionalG2

/-!
# The quartic trace identity for the exceptional types

A finite-dimensional Lie algebra with non-degenerate Killing form `κ` over a field of
characteristic zero whose root system, with respect to a splitting Cartan subalgebra, has a base
with Cartan matrix of type `E₆`, `E₇`, `E₈`, `F₄` or `G₂` satisfies
`tr ((ad x) ^ 4) = c * κ (x, x) ^ 2` with a constant `c` (namely `5 / (2 (dim L + 2))`).
-/

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- The fourth power trace of a Lie algebra of exceptional type is a multiple of the square of
the Killing form. -/
theorem exists_trace_ad_pow_four_eq_of_cartanMatrix_eq (b : (rootSystem H).Base)
    (h : (∃ e : b.support ≃ Fin 6, b.cartanMatrix.reindex e e = CartanMatrix.E₆) ∨
      (∃ e : b.support ≃ Fin 7, b.cartanMatrix.reindex e e = CartanMatrix.E₇) ∨
      (∃ e : b.support ≃ Fin 8, b.cartanMatrix.reindex e e = CartanMatrix.E₈) ∨
      (∃ e : b.support ≃ Fin 4, b.cartanMatrix.reindex e e = CartanMatrix.F₄) ∨
      ∃ e : b.support ≃ Fin 2, b.cartanMatrix.reindex e e = CartanMatrix.G₂) :
    ∃ c : K, ∀ x : L, LinearMap.trace K L (ad K L x ^ 4) = c * killingForm K L x x ^ 2 := by
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
  · exact ⟨_, trace_ad_pow_four_eq_of_cartanMatrix_eq_E₆ b e h⟩
  · exact ⟨_, trace_ad_pow_four_eq_of_cartanMatrix_eq_E₇ b e h⟩
  · exact ⟨_, trace_ad_pow_four_eq_of_cartanMatrix_eq_E₈ b e h⟩
  · exact ⟨_, trace_ad_pow_four_eq_of_cartanMatrix_eq_F₄ b e h⟩
  · exact ⟨_, trace_ad_pow_four_eq_of_cartanMatrix_eq_G₂ b e h⟩

end LieAlgebra.IsKilling
