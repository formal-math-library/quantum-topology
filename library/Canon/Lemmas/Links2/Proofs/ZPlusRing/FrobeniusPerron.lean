import Canon.Other.Proofs.Category.BasedRing.FPDim
import Canon.RingTheory.FrobeniusPerronDim
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Frobenius–Perron dimensions of based rings

The proofs on fusion rings take the Frobenius–Perron dimension of a basis element from the spectrum
of the real matrix of left multiplication; the official notion takes it from the eigenvalues of left
multiplication on the real vector space of the ring. This file proves that the two dimensions of
the elements, and the two dimensions of the ring, agree for every ring with a finite basis over the
integers.
-/

open Module
open scoped TensorProduct

namespace Published2.Links.ZPlusRing

variable {ι A : Type*} [Ring A]

/-- A real number is in the spectrum of the real matrix of left multiplication by an element exactly
when it is an eigenvalue of left multiplication on the real vector space `ℝ ⊗ A`. -/
theorem mem_spectrum_realLeftMulMatrix_iff [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (x : A)
    (r : ℝ) :
    r ∈ spectrum ℝ (Canon.BasedRing.realLeftMulMatrix b x) ↔
      End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r := by
  have : Module.Finite ℝ (ℝ ⊗[ℤ] A) := Module.Finite.of_basis (Algebra.TensorProduct.basis ℝ b)
  have h : Canon.BasedRing.realLeftMulMatrix b x =
      LinearMap.toMatrixAlgEquiv (Algebra.TensorProduct.basis ℝ b)
        ((LinearMap.mul ℤ A x).baseChange ℝ) :=
    (LinearMap.toMatrix_baseChange ℝ (LinearMap.mul ℤ A x) b b).symm
  rw [h, AlgEquiv.spectrum_eq, End.hasEigenvalue_iff_mem_spectrum]

/-- The Frobenius–Perron dimension of the proofs is the official one: for every element of every
ring with a finite basis over the integers. -/
theorem fpDim_eq_FPdim [Finite ι] (b : Basis ι ℤ A) (x : A) :
    Canon.BasedRing.fpDim b x = ZPlusRingB.FPdim b x := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ i, sSup {r : ℝ | 0 ≤ r ∧
      r ∈ spectrum ℝ (Canon.BasedRing.realLeftMulMatrix b (b i))} =
        ZPlusRingB.perronEigenvalue (b i) by
    have h' : Canon.BasedRing.fpDim b = b.constr ℤ fun i => ZPlusRingB.perronEigenvalue (b i) :=
      b.ext fun i => by rw [Canon.BasedRing.fpDim_basis, Basis.constr_basis, h]
    exact DFunLike.congr_fun h' x
  intro i
  simp only [mem_spectrum_realLeftMulMatrix_iff, ZPlusRingB.perronEigenvalue]

/-- The Frobenius–Perron dimension of a ring in the proofs is the official one: for every ring with
a finite basis over the integers. -/
theorem fpDimTotal_eq_FPdimRing [Finite ι] (b : Basis ι ℤ A) :
    Canon.BasedRing.fpDimTotal b = ZPlusRingB.FPdimRing b := by
  simp only [Canon.BasedRing.fpDimTotal, ZPlusRingB.FPdimRing, fpDim_eq_FPdim]

end Published2.Links.ZPlusRing
