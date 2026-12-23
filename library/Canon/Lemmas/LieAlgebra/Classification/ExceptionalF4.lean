/-
The positive roots of the root system of type F₄ and the quartic trace identity of the Lie
algebras of type F₄.
-/
import Canon.Lemmas.LieAlgebra.Classification.RootMoments

/-!
# Type F₄: positive roots and the quartic trace identity

The 24 positive roots of the root system with Cartan matrix `CartanMatrix.F₄`, in simple
root coordinates, with the certificate `CartanMatrix.IsPositiveRootList` and the fourth moment
identity, both checked by kernel computation.  Consequence: a finite-dimensional Lie algebra with
non-degenerate Killing form `κ` whose root system has a base with this Cartan matrix (it has
dimension 52) satisfies `tr ((ad x) ^ 4) = 5 / 108 * κ (x, x) ^ 2`.
-/

namespace CartanMatrix

/-- The positive roots of the root system of type `F₄`, in coordinates with respect to the
simple roots in the numbering of `CartanMatrix.F₄`, by increasing height. -/
def positiveRootsF₄ : List (Fin 4 → ℤ) :=
  [![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 1, 0],
   ![1, 1, 0, 0], ![0, 1, 1, 1], ![0, 1, 2, 0], ![1, 1, 1, 0], ![0, 1, 2, 1], ![1, 1, 1, 1],
   ![1, 1, 2, 0], ![0, 1, 2, 2], ![1, 1, 2, 1], ![1, 2, 2, 0], ![1, 1, 2, 2], ![1, 2, 2, 1],
   ![1, 2, 2, 2], ![1, 2, 3, 1], ![1, 2, 3, 2], ![1, 2, 4, 2], ![1, 3, 4, 2], ![2, 3, 4, 2]]

/-- The list `CartanMatrix.positiveRootsF₄` is a list of positive roots for the Cartan matrix
of type `F₄`. -/
theorem isPositiveRootList_F₄ : IsPositiveRootList F₄ positiveRootsF₄ where
  nodup := by decide +kernel
  nonneg := by decide +kernel
  single_mem := by decide +kernel
  closed := by decide +kernel
  lower := by decide +kernel

/-- The fourth moment identity of the positive roots of type `F₄`, with constant `5 / 108`. -/
theorem hasFourthMoment_F₄ :
    ∀ i j k l : Fin 4, i ≤ j → j ≤ k → k ≤ l → HasFourthMoment positiveRootsF₄ 5 108 i j k l := by
  decide +kernel

end CartanMatrix

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- The quartic trace identity of a Lie algebra of type `F₄`:
`tr ((ad x) ^ 4) = 5 / 108 * κ (x, x) ^ 2` for the Killing form `κ`. -/
theorem trace_ad_pow_four_eq_of_cartanMatrix_eq_F₄ (b : (rootSystem H).Base)
    (e : b.support ≃ Fin 4) (h : b.cartanMatrix.reindex e e = CartanMatrix.F₄) (x : L) :
    LinearMap.trace K L (ad K L x ^ 4) = 5 / 108 * killingForm K L x x ^ 2 := by
  have hx := trace_ad_pow_four_eq_of_isPositiveRootList (K := K) b e h
    CartanMatrix.isPositiveRootList_F₄ (p := 5) (q := 108) (by norm_num)
    CartanMatrix.hasFourthMoment_F₄ x
  rw [hx]
  norm_num

end LieAlgebra.IsKilling
