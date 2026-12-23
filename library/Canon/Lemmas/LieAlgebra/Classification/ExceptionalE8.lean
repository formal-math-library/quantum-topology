/-
The positive roots of the root system of type E₈ and the quartic trace identity of the Lie
algebras of type E₈.
-/
import Canon.Lemmas.LieAlgebra.Classification.RootMoments

/-!
# Type E₈: positive roots and the quartic trace identity

The 120 positive roots of the root system with Cartan matrix `CartanMatrix.E₈`, in simple
root coordinates, with the certificate `CartanMatrix.IsPositiveRootList` and the fourth moment
identity, both checked by kernel computation.  Consequence: a finite-dimensional Lie algebra with
non-degenerate Killing form `κ` whose root system has a base with this Cartan matrix (it has
dimension 248) satisfies `tr ((ad x) ^ 4) = 1 / 100 * κ (x, x) ^ 2`.
-/

namespace CartanMatrix

/-- The positive roots of the root system of type `E₈`, in coordinates with respect to the
simple roots in the numbering of `CartanMatrix.E₈`, by increasing height. -/
def positiveRootsE₈ : List (Fin 8 → ℤ) :=
  [![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
   ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
   ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1],
   ![0, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 0],
   ![0, 0, 1, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 0], ![0, 0, 0, 1, 1, 1, 0, 0],
   ![0, 0, 1, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 0, 0, 0, 0],
   ![1, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 1], ![0, 0, 0, 1, 1, 1, 1, 0],
   ![0, 0, 1, 1, 1, 1, 0, 0], ![0, 1, 0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0, 0, 0],
   ![1, 0, 1, 1, 1, 0, 0, 0], ![1, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1, 1],
   ![0, 0, 1, 1, 1, 1, 1, 0], ![0, 1, 0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1, 0, 0],
   ![0, 1, 1, 2, 1, 0, 0, 0], ![1, 0, 1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 0, 0, 0],
   ![0, 0, 1, 1, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, 0],
   ![0, 1, 1, 2, 1, 1, 0, 0], ![1, 0, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 0, 0],
   ![1, 1, 1, 2, 1, 0, 0, 0], ![0, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 1, 1, 0],
   ![0, 1, 1, 2, 2, 1, 0, 0], ![1, 0, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 0],
   ![1, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0], ![0, 1, 1, 2, 1, 1, 1, 1],
   ![0, 1, 1, 2, 2, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 1, 1, 0],
   ![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 0], ![0, 1, 1, 2, 2, 1, 1, 1],
   ![0, 1, 1, 2, 2, 2, 1, 0], ![1, 1, 1, 2, 1, 1, 1, 1], ![1, 1, 1, 2, 2, 1, 1, 0],
   ![1, 1, 2, 2, 1, 1, 1, 0], ![1, 1, 2, 2, 2, 1, 0, 0], ![0, 1, 1, 2, 2, 2, 1, 1],
   ![1, 1, 1, 2, 2, 1, 1, 1], ![1, 1, 1, 2, 2, 2, 1, 0], ![1, 1, 2, 2, 1, 1, 1, 1],
   ![1, 1, 2, 2, 2, 1, 1, 0], ![1, 1, 2, 3, 2, 1, 0, 0], ![0, 1, 1, 2, 2, 2, 2, 1],
   ![1, 1, 1, 2, 2, 2, 1, 1], ![1, 1, 2, 2, 2, 1, 1, 1], ![1, 1, 2, 2, 2, 2, 1, 0],
   ![1, 1, 2, 3, 2, 1, 1, 0], ![1, 2, 2, 3, 2, 1, 0, 0], ![1, 1, 1, 2, 2, 2, 2, 1],
   ![1, 1, 2, 2, 2, 2, 1, 1], ![1, 1, 2, 3, 2, 1, 1, 1], ![1, 1, 2, 3, 2, 2, 1, 0],
   ![1, 2, 2, 3, 2, 1, 1, 0], ![1, 1, 2, 2, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 2, 1, 1],
   ![1, 1, 2, 3, 3, 2, 1, 0], ![1, 2, 2, 3, 2, 1, 1, 1], ![1, 2, 2, 3, 2, 2, 1, 0],
   ![1, 1, 2, 3, 2, 2, 2, 1], ![1, 1, 2, 3, 3, 2, 1, 1], ![1, 2, 2, 3, 2, 2, 1, 1],
   ![1, 2, 2, 3, 3, 2, 1, 0], ![1, 1, 2, 3, 3, 2, 2, 1], ![1, 2, 2, 3, 2, 2, 2, 1],
   ![1, 2, 2, 3, 3, 2, 1, 1], ![1, 2, 2, 4, 3, 2, 1, 0], ![1, 1, 2, 3, 3, 3, 2, 1],
   ![1, 2, 2, 3, 3, 2, 2, 1], ![1, 2, 2, 4, 3, 2, 1, 1], ![1, 2, 3, 4, 3, 2, 1, 0],
   ![1, 2, 2, 3, 3, 3, 2, 1], ![1, 2, 2, 4, 3, 2, 2, 1], ![1, 2, 3, 4, 3, 2, 1, 1],
   ![2, 2, 3, 4, 3, 2, 1, 0], ![1, 2, 2, 4, 3, 3, 2, 1], ![1, 2, 3, 4, 3, 2, 2, 1],
   ![2, 2, 3, 4, 3, 2, 1, 1], ![1, 2, 2, 4, 4, 3, 2, 1], ![1, 2, 3, 4, 3, 3, 2, 1],
   ![2, 2, 3, 4, 3, 2, 2, 1], ![1, 2, 3, 4, 4, 3, 2, 1], ![2, 2, 3, 4, 3, 3, 2, 1],
   ![1, 2, 3, 5, 4, 3, 2, 1], ![2, 2, 3, 4, 4, 3, 2, 1], ![1, 3, 3, 5, 4, 3, 2, 1],
   ![2, 2, 3, 5, 4, 3, 2, 1], ![2, 2, 4, 5, 4, 3, 2, 1], ![2, 3, 3, 5, 4, 3, 2, 1],
   ![2, 3, 4, 5, 4, 3, 2, 1], ![2, 3, 4, 6, 4, 3, 2, 1], ![2, 3, 4, 6, 5, 3, 2, 1],
   ![2, 3, 4, 6, 5, 4, 2, 1], ![2, 3, 4, 6, 5, 4, 3, 1], ![2, 3, 4, 6, 5, 4, 3, 2]]

/-- The list `CartanMatrix.positiveRootsE₈` is a list of positive roots for the Cartan matrix
of type `E₈`. -/
theorem isPositiveRootList_E₈ : IsPositiveRootList E₈ positiveRootsE₈ where
  nodup := by decide +kernel
  nonneg := by decide +kernel
  single_mem := by decide +kernel
  closed := by decide +kernel
  lower := by decide +kernel

/-- The fourth moment identity of the positive roots of type `E₈`, with constant `1 / 100`. -/
theorem hasFourthMoment_E₈ :
    ∀ i j k l : Fin 8, i ≤ j → j ≤ k → k ≤ l → HasFourthMoment positiveRootsE₈ 1 100 i j k l := by
  decide +kernel

end CartanMatrix

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- The quartic trace identity of a Lie algebra of type `E₈`:
`tr ((ad x) ^ 4) = 1 / 100 * κ (x, x) ^ 2` for the Killing form `κ`. -/
theorem trace_ad_pow_four_eq_of_cartanMatrix_eq_E₈ (b : (rootSystem H).Base)
    (e : b.support ≃ Fin 8) (h : b.cartanMatrix.reindex e e = CartanMatrix.E₈) (x : L) :
    LinearMap.trace K L (ad K L x ^ 4) = 1 / 100 * killingForm K L x x ^ 2 := by
  have hx := trace_ad_pow_four_eq_of_isPositiveRootList (K := K) b e h
    CartanMatrix.isPositiveRootList_E₈ (p := 1) (q := 100) (by norm_num)
    CartanMatrix.hasFourthMoment_E₈ x
  rw [hx]
  norm_num

end LieAlgebra.IsKilling
