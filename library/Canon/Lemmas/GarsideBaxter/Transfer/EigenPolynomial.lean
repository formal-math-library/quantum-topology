/-
Eigenvalue series of matrix series with a polynomial quotient.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Eigenvalue series of polynomial matrix series

If a series of matrices over an algebra `R` divided by a scalar series `f` is a polynomial, then
the series of eigenvalues of a common eigenvector over a field is `f` times a polynomial; rescaling
the series by `a` rescales the eigenvalues.

## Main statements

* `GarsideBaxter.Transfer.exists_polynomial_of_mulVec`.
* `GarsideBaxter.Transfer.exists_rescale_polynomial`.
-/

open Finset Matrix

namespace GarsideBaxter.Transfer

variable {R L : Type*} [CommRing R] [Field L] [Algebra ℂ R] [Algebra R L] [Algebra ℂ L]
  [IsScalarTower ℂ R L] {n : Type*} [Fintype n]

/-- The eigenvalues of a common eigenvector of the coefficients of `f` times a polynomial series
of matrices form `f` times a polynomial. -/
theorem exists_polynomial_of_mulVec (T : ℕ → Matrix n n R) {f g : PowerSeries ℂ} (hfg : f * g = 1)
    {N : ℕ} (hN : ∀ m, N < m → ∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 g • T p.2 = 0)
    {w : n → L} (hw : w ≠ 0) {μ : ℕ → L}
    (hμ : ∀ m, ((T m).map (algebraMap R L)).mulVec w = μ m • w) :
    ∃ Q : Polynomial L,
      PowerSeries.mk μ = f.map (algebraMap ℂ L) * (Q : PowerSeries L) := by
  classical
  set G := g.map (algebraMap ℂ L) * PowerSeries.mk μ with hG
  have hcoeff : ∀ m, N < m → PowerSeries.coeff m G = 0 := fun m hm => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have h : ((∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 g • T p.2).map
        (algebraMap R L)).mulVec w i = 0 := by
      rw [hN m hm, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec, Pi.zero_apply]
    have hsmul : ∀ (c : ℂ) (M : Matrix n n R),
        (c • M).map (algebraMap R L) = algebraMap ℂ L c • M.map (algebraMap R L) := fun c M => by
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply]
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, smul_eq_mul]
    rw [show (∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 g • T p.2).map (algebraMap R L) =
      ∑ p ∈ antidiagonal m, algebraMap ℂ L (PowerSeries.coeff p.1 g) •
        (T p.2).map (algebraMap R L) from by
        rw [← RingHom.mapMatrix_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => hsmul _ _, Matrix.sum_mulVec, Finset.sum_apply] at h
    simp only [Matrix.smul_mulVec, hμ, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      ← Finset.sum_mul] at h
    rw [PowerSeries.coeff_mul]
    simpa [show w i ≠ 0 from hi] using h
  refine ⟨PowerSeries.trunc (N + 1) G, ?_⟩
  have hQ : ((PowerSeries.trunc (N + 1) G : Polynomial L) : PowerSeries L) = G := by
    ext m
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · rfl
    · exact (hcoeff m (by omega)).symm
  rw [hQ, hG, ← mul_assoc, ← map_mul, hfg, map_one, one_mul]

/-- If every eigenvalue series of `T` is `f` times a polynomial, the eigenvalue series of the
rescaled matrices `a ^ m • T m` are the rescaled ones. -/
theorem exists_rescale_polynomial (T T' : ℕ → Matrix n n R) (a : ℂˣ)
    (hT' : ∀ m, T' m = algebraMap ℂ R ((a : ℂ) ^ m) • T m) {f : PowerSeries ℂ} {w : n → L}
    (hT : ∀ ν : ℕ → L, (∀ m, ((T m).map (algebraMap R L)).mulVec w = ν m • w) →
      ∃ Q : Polynomial L, PowerSeries.mk ν = f.map (algebraMap ℂ L) * (Q : PowerSeries L))
    {μ : ℕ → L} (hμ : ∀ m, ((T' m).map (algebraMap R L)).mulVec w = μ m • w) :
    ∃ Q : Polynomial L, PowerSeries.mk μ =
      PowerSeries.rescale (algebraMap ℂ L a)
        (f.map (algebraMap ℂ L) * (Q : PowerSeries L)) := by
  set c := algebraMap ℂ L a with hc
  have hc0 : c ≠ 0 := (map_ne_zero _).2 a.ne_zero
  obtain ⟨Q, hQ⟩ := hT (fun m => (c ^ m)⁻¹ * μ m) fun m => by
    have h := hμ m
    rw [hT', show (algebraMap ℂ R ((a : ℂ) ^ m) • T m).map (algebraMap R L) =
      c ^ m • (T m).map (algebraMap R L) by
        ext x y; simp [hc, IsScalarTower.algebraMap_apply ℂ R L],
      Matrix.smul_mulVec] at h
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ (pow_ne_zero m hc0), one_smul]
  refine ⟨Q, ?_⟩
  rw [← hQ]
  ext m
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    mul_inv_cancel_left₀ (pow_ne_zero m hc0)]

end GarsideBaxter.Transfer
