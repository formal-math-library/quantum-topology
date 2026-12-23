/-
Families with the rules of the threaded curves of the torus: the two versions.
-/
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Other.Proofs.Lemmas.Skein.Torus.ProductToSum

/-!
# The product-to-sum formula in the two parts of the library

The official elements `(p, q)_T` of the skein algebra of the torus are `Skein.torusThreaded`.  The
proofs speak of a family of elements of any algebra, indexed by the integer vectors: it is threaded
if it takes the values of the Chebyshev polynomials at the multiples of a primitive vector
(`Canon.ProductToSum.IsThreaded`), and it satisfies the product-to-sum formula at two vectors
(`Canon.ProductToSum.Holds`).  The families with both properties are the images of the official
elements under the algebra maps from the skein algebra of the torus.

## Main statements

* `Published2.Links.ProductToSum.isThreaded_and_holds_iff`: the families of the proofs.
* `Published2.Links.ProductToSum.isThreaded_torusThreaded`,
  `Published2.Links.ProductToSum.holds_torusThreaded`: the official elements are one of them.
-/

open Polynomial Skein

namespace Published2.Links.ProductToSum

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- The threaded curves of the torus are threaded in the sense of the proofs. -/
theorem isThreaded_torusThreaded (A : Rˣ) :
    Canon.ProductToSum.IsThreaded R (torusThreaded R A) := fun n v hv => by
  rw [torusThreaded_zsmul R A hv, torusThreaded_of_isCoprime R A hv]

/-- The threaded curves of the torus satisfy the product-to-sum formula of the proofs. -/
theorem holds_torusThreaded (A : Rˣ) (v w : ℤ × ℤ) :
    Canon.ProductToSum.Holds A (torusThreaded R A) v w :=
  torusThreaded_mul_eq R A v.1 v.2 w.1 w.2

/-- **Threaded families with the product-to-sum formula.**  A family in an algebra is threaded and
satisfies the product-to-sum formula at all pairs of vectors exactly if it is the image of the
threaded curves of the torus under an algebra map from the skein algebra of the torus, which is then
unique. -/
theorem isThreaded_and_holds_iff (A : Rˣ) {T : ℤ × ℤ → S} :
    (Canon.ProductToSum.IsThreaded R T ∧ ∀ v w, Canon.ProductToSum.Holds A T v w) ↔
      ∃! φ : SkeinAlgebra Surface.torusOrientation R A →ₐ[R] S,
        ∀ v, φ (torusThreaded R A v) = T v := by
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨b, hb⟩ := exists_basis_repFamily_torusThreaded
      (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
    obtain ⟨φ, hφ⟩ := TorusProductToSum.exists_algHom_of_basis
      (torusThreaded_isThreadedFamily R A) b hb
      ⟨Canon.ProductToSum.apply_zero h, Canon.ProductToSum.apply_neg h, h'⟩
    refine ⟨φ, hφ, fun ψ hψ => AlgHom.ext_of_adjoin_eq_top (adjoin_torusThreaded_eq_top R A) ?_⟩
    rintro _ (rfl | rfl | rfl) <;> rw [hφ, hψ]
  · rintro ⟨φ, hφ, -⟩
    refine ⟨fun n v hv => ?_, fun v w => ?_⟩
    · rw [← hφ, ← hφ, isThreaded_torusThreaded A n v hv, aeval_algHom_apply]
    · rw [Canon.ProductToSum.Holds, ← hφ, ← hφ, ← hφ, ← hφ, ← map_mul, holds_torusThreaded, map_add,
        map_smul, map_smul]

end Published2.Links.ProductToSum
