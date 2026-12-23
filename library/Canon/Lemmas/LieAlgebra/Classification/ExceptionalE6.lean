/-
The positive roots of the root system of type E₆ and the quartic trace identity of the Lie
algebras of type E₆.
-/
import Canon.Lemmas.LieAlgebra.Classification.RootMoments

/-!
# Type E₆: positive roots and the quartic trace identity

The 36 positive roots of the root system with Cartan matrix `CartanMatrix.E₆`, in simple
root coordinates, with the certificate `CartanMatrix.IsPositiveRootList` and the fourth moment
identity, both checked by kernel computation.  Consequence: a finite-dimensional Lie algebra with
non-degenerate Killing form `κ` whose root system has a base with this Cartan matrix (it has
dimension 78) satisfies `tr ((ad x) ^ 4) = 1 / 32 * κ (x, x) ^ 2`.
-/

namespace CartanMatrix

/-- The positive roots of the root system of type `E₆`, in coordinates with respect to the
simple roots in the numbering of `CartanMatrix.E₆`, by increasing height. -/
def positiveRootsE₆ : List (Fin 6 → ℤ) :=
  [![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0],
   ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 0],
   ![0, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 1],
   ![0, 0, 1, 1, 1, 0], ![0, 1, 0, 1, 1, 0], ![0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0],
   ![0, 0, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1], ![0, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 0],
   ![1, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 0], ![1, 0, 1, 1, 1, 1],
   ![1, 1, 1, 1, 1, 0], ![0, 1, 1, 2, 1, 1], ![1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 0],
   ![0, 1, 1, 2, 2, 1], ![1, 1, 1, 2, 1, 1], ![1, 1, 2, 2, 1, 0], ![1, 1, 1, 2, 2, 1],
   ![1, 1, 2, 2, 1, 1], ![1, 1, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 1], ![1, 2, 2, 3, 2, 1]]

/-- The list `CartanMatrix.positiveRootsE₆` is a list of positive roots for the Cartan matrix
of type `E₆`. -/
theorem isPositiveRootList_E₆ : IsPositiveRootList E₆ positiveRootsE₆ where
  nodup := by decide +kernel
  nonneg := by decide +kernel
  single_mem := by decide +kernel
  closed := by decide +kernel
  lower := by decide +kernel

/-- The fourth moment identity of the positive roots of type `E₆`, with constant `1 / 32`. -/
theorem hasFourthMoment_E₆ :
    ∀ i j k l : Fin 6, i ≤ j → j ≤ k → k ≤ l → HasFourthMoment positiveRootsE₆ 1 32 i j k l := by
  decide +kernel

end CartanMatrix

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- The quartic trace identity of a Lie algebra of type `E₆`:
`tr ((ad x) ^ 4) = 1 / 32 * κ (x, x) ^ 2` for the Killing form `κ`. -/
theorem trace_ad_pow_four_eq_of_cartanMatrix_eq_E₆ (b : (rootSystem H).Base)
    (e : b.support ≃ Fin 6) (h : b.cartanMatrix.reindex e e = CartanMatrix.E₆) (x : L) :
    LinearMap.trace K L (ad K L x ^ 4) = 1 / 32 * killingForm K L x x ^ 2 := by
  have hx := trace_ad_pow_four_eq_of_isPositiveRootList (K := K) b e h
    CartanMatrix.isPositiveRootList_E₆ (p := 1) (q := 32) (by norm_num)
    CartanMatrix.hasFourthMoment_E₆ x
  rw [hx]
  norm_num

end LieAlgebra.IsKilling
