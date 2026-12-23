/-
Composition over the scalars is the tensor product in the free algebra on two letters.
-/
import Canon.Lemmas.HigherCat.AugmentedSubspaces
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# The composite of two bimodules over the scalars

In the free algebra on two letters `x` and `y` the products `x ^ i * y ^ j` are linearly
independent, and they span the product of the polynomials in `x` by the polynomials in `y`.  So
this product, the composite over the scalars of a right and a left module, has the basis of the
tensor product `k[x] ⊗ k[y]`.

## Main results

* `HigherCat.linearIndependent_pow_mul_pow`, `HigherCat.polynomialSubspace_mul_eq_span`.
-/

universe u

open FreeAlgebra

namespace HigherCat

variable (k : Type u) [CommRing k]

/-- The products of a power of `x` by a power of `y` in the free algebra are linearly
independent. -/
theorem linearIndependent_pow_mul_pow :
    LinearIndependent k fun p : ℕ × ℕ =>
      ι k (0 : Fin 2) ^ p.1 * ι k (1 : Fin 2) ^ p.2 := by
  let w : ℕ × ℕ → FreeMonoid (Fin 2) := fun p =>
    FreeMonoid.of 0 ^ p.1 * FreeMonoid.of 1 ^ p.2
  have hlist : ∀ (a : Fin 2) (n : ℕ),
      (FreeMonoid.of a ^ n).toList = List.replicate n a := fun a n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', FreeMonoid.toList_mul, ih]; rfl
  have hw : Function.Injective w := fun p q h => by
    have h' := congrArg FreeMonoid.toList h
    simp only [w, FreeMonoid.toList_mul, hlist] at h'
    exact Prod.ext (by simpa [List.count_replicate] using congrArg (List.count (0 : Fin 2)) h')
      (by simpa [List.count_replicate] using congrArg (List.count (1 : Fin 2)) h')
  have heq : (fun p : ℕ × ℕ => ι k (0 : Fin 2) ^ p.1 * ι k (1 : Fin 2) ^ p.2) =
      (FreeAlgebra.basisFreeMonoid k (Fin 2)) ∘ w := funext fun p => by
    simp [w, FreeAlgebra.basisFreeMonoid, equivMonoidAlgebraFreeMonoid]
  rw [heq]
  exact (FreeAlgebra.basisFreeMonoid k (Fin 2)).linearIndependent.comp w hw

/-- The polynomials in one letter are spanned by its powers. -/
theorem polynomialSubspace_eq_span (i : Fin 2) :
    (polynomialSubspace k i).1 =
      Submodule.span k (Set.range fun n : ℕ => ι k i ^ n) := by
  show Subalgebra.toSubmodule (Algebra.adjoin k {ι k i}) = _
  rw [Algebra.adjoin_eq_span]
  congr 1
  ext z
  exact Submonoid.mem_closure_singleton

/-- The product of the polynomials in `x` by those in `y` is spanned by the products
`x ^ i * y ^ j`, which form a basis of it. -/
theorem polynomialSubspace_mul_eq_span :
    (polynomialSubspace k 0 * polynomialSubspace k 1).1 =
      Submodule.span k (Set.range fun p : ℕ × ℕ =>
        ι k (0 : Fin 2) ^ p.1 * ι k (1 : Fin 2) ^ p.2) := by
  show (polynomialSubspace k 0).1 * (polynomialSubspace k 1).1 = _
  rw [polynomialSubspace_eq_span, polynomialSubspace_eq_span, Submodule.span_mul_span]
  congr 1
  ext z
  simp [Set.mem_mul]

end HigherCat
