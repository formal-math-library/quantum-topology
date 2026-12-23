/-
Eigenvalues of endomorphisms of webs with integral splittings, in any degree.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeCriterion

/-!
# Eigenvalues in any degree

An endomorphism of a web with an integral splitting is similar to a matrix of symmetric
polynomials, so its eigenvalues in the rational functions are integral over the polynomials, hence
polynomials.

* `GlFoam.PairsInDegree.eigenvalue_mem_range`: eigenvalues are polynomials.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace PairsInDegree

variable {N : ℕ} {Γ : PlaneWeb} {d : ℤ}
  {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ.colourings N}
    (FractionRing (MvPolynomial (Fin N) ℤ))}

/-- **Eigenvalues are polynomials**, whatever the degree. -/
theorem eigenvalue_mem_range (hM : PairsInDegree M d) (h : HasIntegralSplitting N Γ)
    {s : FractionRing (MvPolynomial (Fin N) ℤ)}
    {v : {γ // γ ∈ Γ.colourings N} → FractionRing (MvPolynomial (Fin N) ℤ)} (hv : v ≠ 0)
    (hs : Matrix.vecMul v M = s • v) :
    s ∈ (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))).range := by
  classical
  set ι := algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
  obtain ⟨n, w, C, X, hC, hX, hCX⟩ := h
  choose P hP hPe using fun a b => hM _ _ _ (hX a) _ (hC b)
  have hXMC : X * M * C =
      (Matrix.of P).map (algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))) :=
    Matrix.ext fun a b => (hPe a b).symm
  have key := Matrix.charpoly_mul_comm' C (X * M)
  rw [hXMC, show C * (X * M) = M by rw [← Matrix.mul_assoc, hCX, Matrix.one_mul],
    show (Matrix.of P).map (algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))) =
      ((Matrix.of P).map Subtype.val).map ι from rfl, Matrix.charpoly_map] at key
  have hroot : M.charpoly.eval s = 0 := by
    rw [Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.vecMul_sub, hs, Matrix.scalar_apply, sub_eq_zero]
    funext γ
    simp [Matrix.vecMul_diagonal, mul_comm]
  set Q := Polynomial.X ^ Fintype.card {γ // γ ∈ Γ.colourings N} *
    ((Matrix.of P).map Subtype.val).charpoly with hQ
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (show IsIntegral (MvPolynomial (Fin N) ℤ) s from
      ⟨Q, (Polynomial.monic_X_pow _).mul (Matrix.charpoly_monic _), by
        have e := congrArg (Polynomial.eval s) key
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hroot, mul_zero] at e
        rw [hQ, ← Polynomial.eval_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
        exact e.symm⟩)
  exact ⟨p, hp⟩

end PairsInDegree

end GlFoam
