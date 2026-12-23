/-
Laurent polynomials over a ribbon Hopf algebra.
-/
import Canon.Lemmas.Hopf.RibbonMap
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Laurent polynomials over a ribbon Hopf algebra

The Laurent polynomials `A[T;T⁻¹]` over a Hopf algebra `A` over `k` are a Hopf algebra over `k`
in which `T` is a central group-like element: the tensor product of `A` with the group algebra
of the integers.  A universal R-matrix and a ribbon element of `A` stay a universal R-matrix
and a ribbon element of `A[T;T⁻¹]`, with the same balancing element.

## Main results

* `Hopf.laurentC`: the embedding of `A` as a homomorphism of algebras over `k`.
* `Hopf.IsUniversalRMatrix.laurent`, `Hopf.IsRibbonElement.laurent`,
  `Hopf.balancingElement_laurent`.
-/

open TensorProduct HopfAlgebra LaurentPolynomial

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

variable (k A) in
/-- The embedding of a Hopf algebra `A` over `k` into its Laurent polynomials, as a homomorphism
of algebras over `k`. -/
noncomputable def laurentC : A →ₐ[k] A[T;T⁻¹] := AddMonoidAlgebra.singleZeroAlgHom

@[simp]
theorem laurentC_apply (a : A) : laurentC k A a = C a := rfl

/-- The embedding of `A` into its Laurent polynomials commutes with the coproducts. -/
theorem comul_laurentC (a : A) :
    Coalgebra.comul (R := k) (laurentC k A a) =
      Algebra.TensorProduct.map (laurentC k A) (laurentC k A) (Coalgebra.comul (R := k) a) := by
  rw [laurentC_apply, comul_C]
  generalize Coalgebra.comul (R := k) a = Y
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c d => rfl

/-- The two-tensor `T ^ n ⊗ T ^ n` is central. -/
theorem T_tmul_T_mul (n : ℤ) (Y : A[T;T⁻¹] ⊗[k] A[T;T⁻¹]) :
    ((T n : A[T;T⁻¹]) ⊗ₜ[k] (T n : A[T;T⁻¹])) * Y = Y * (T n ⊗ₜ[k] T n) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, T_mul, T_mul]

variable {R : A ⊗[k] A} {v : A}

/-- The image of a universal R-matrix of `A` intertwines the coproduct of the Laurent
polynomials with the opposite coproduct. -/
theorem IsUniversalRMatrix.map_laurentC_mul_comul (hR : IsUniversalRMatrix k R)
    (x : A[T;T⁻¹]) :
    Algebra.TensorProduct.map (laurentC k A) (laurentC k A) R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) *
        Algebra.TensorProduct.map (laurentC k A) (laurentC k A) R := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | C_mul_T n a =>
    rw [Bialgebra.comul_mul, comul_T, ← laurentC_apply (k := k), comul_laurentC, comm_mul,
      comm_map, TensorProduct.comm_tmul, ← mul_assoc, ← map_mul, hR.mul_comul, map_mul,
      mul_assoc, mul_assoc, T_tmul_T_mul]

/-- A universal R-matrix of `A` is a universal R-matrix of the Laurent polynomials over `A`. -/
theorem IsUniversalRMatrix.laurent (hR : IsUniversalRMatrix k R) :
    IsUniversalRMatrix k (Algebra.TensorProduct.map (laurentC k A) (laurentC k A) R) :=
  hR.map (laurentC k A) comul_laurentC hR.map_laurentC_mul_comul

/-- A ribbon element of `A` is a ribbon element of the Laurent polynomials over `A`. -/
theorem IsRibbonElement.laurent (hv : IsRibbonElement k R v) :
    IsRibbonElement k (Algebra.TensorProduct.map (laurentC k A) (laurentC k A) R)
      (laurentC k A v) := by
  refine hv.map (laurentC k A) comul_laurentC (fun a => counit_C a) (fun a => antipode_C a)
    hv.toIsUniversalRMatrix.map_laurentC_mul_comul fun x => ?_
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, add_mul, hp, hq]
  | C_mul_T n a =>
    rw [laurentC_apply, ← mul_assoc, ← map_mul, hv.central, map_mul, mul_assoc, mul_assoc,
      T_mul]

/-- The balancing element of the images of a two-tensor and of an invertible element in the
Laurent polynomials is the image of their balancing element. -/
theorem balancingElement_laurent (X : A ⊗[k] A) (hv : IsUnit v) :
    balancingElement k (Algebra.TensorProduct.map (laurentC k A) (laurentC k A) X)
        (laurentC k A v) =
      laurentC k A (balancingElement k X v) :=
  balancingElement_map (laurentC k A) (fun a => antipode_C a) X hv

end Hopf
