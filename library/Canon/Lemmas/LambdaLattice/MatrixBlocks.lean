import Canon.Lemmas.Algebra.FiniteStarAlgebra
import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.LambdaLattice.CommutingSquares

/-!
# The algebras of a λ-lattice are C*-algebras

A λ-lattice keeps the algebras `alg i j` as `*`-algebras of finite dimension, without a norm. Each
of them is `*`-isomorphic to a finite direct sum of full matrix algebras, so it is a
finite-dimensional C*-algebra.
-/

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- Each algebra of a λ-lattice of commuting squares is a finite-dimensional C*-algebra: it is
`*`-isomorphic to a finite direct sum of full matrix algebras. -/
theorem CommutingSquareLattice.exists_starAlgEquiv_multiMatrixAlgebra
    (L : CommutingSquareLattice 𝔄) (i j : ℕ) : ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, NeZero (n i)) ∧
      Nonempty (L.alg i j ≃⋆ₐ[ℂ] MultiMatrixAlgebra n) :=
  have := L.alg_finite i j
  MultiMatrixAlgebra.exists_starAlgEquiv_iff.2 fun _ hx =>
    Subtype.ext (L.star_mul_self_eq_zero_iff.1 (congrArg Subtype.val hx))

/-- Each algebra of a tracial λ-lattice is a finite-dimensional C*-algebra: it is `*`-isomorphic to
a finite direct sum of full matrix algebras. -/
theorem LambdaLattice.exists_starAlgEquiv_multiMatrixAlgebra (L : LambdaLattice 𝔄) (i j : ℕ) :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, NeZero (n i)) ∧
      Nonempty (L.alg i j ≃⋆ₐ[ℂ] MultiMatrixAlgebra n) :=
  have := L.alg_finite i j
  MultiMatrixAlgebra.exists_starAlgEquiv_iff.2 fun _ hx =>
    Subtype.ext (L.star_mul_self_eq_zero_iff.1 (congrArg Subtype.val hx))
