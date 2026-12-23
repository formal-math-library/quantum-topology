/-
The parameters of the framed Homfly skein for the vector module of type A, as values.
-/
import Canon.Lemmas.Links3.Proofs.Homfly.RankParameters
import Canon.Published3.Homfly.RankSpecialisation

/-!
# The parameters for the vector module as values of the specialisation

The parameters `x`, `v`, `s` that some proofs use for the vector module of the quantum group of type
`A_n` are the values of the official specialisation to `sl_{n+1}`.
-/

namespace Published3.Links.HomflyRankParameters

open HomflyRank

/-- **The parameters for the vector module of type `A_n`** are the values of the official
specialisation to `sl_{n+1}`, over a field: it takes `x` to `hX`, `v` to `hV`, and `z` to the
difference of `hS` and its inverse. -/
theorem slSpecialisation_mk {K : Type*} [Field K] (t : Kˣ) (n : ℕ) :
    slSpecialisation t (n + 1) (.mk (.x false)) = (QuantumInvariant.hX t : K) ∧
      slSpecialisation t (n + 1) (.mk (.v false)) = (QuantumInvariant.hV t n : K) ∧
      slSpecialisation t (n + 1) (.mk .z) =
        (QuantumInvariant.hS t n : K) - ((QuantumInvariant.hS t n)⁻¹ : Kˣ) := by
  simp only [slSpecialisation, ParameterRing.mk, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X',
    slValue, homflyRankParameters_succ, and_self]

end Published3.Links.HomflyRankParameters
