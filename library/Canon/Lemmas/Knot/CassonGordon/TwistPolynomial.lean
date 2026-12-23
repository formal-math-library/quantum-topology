/-
The Alexander polynomial of a knot with the Seifert matrix of a twist knot.
-/
import Canon.Lemmas.Knot.AlgebraicallySlice.SquareDeterminant
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.LaurentPolynomial.ConwayVariable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Alexander polynomial of the twist matrices

A knot of the 3-sphere with the Seifert matrix with rows `-1, 1` and `0, n` has the Conway
normalised Alexander polynomial `- n t + (2 n + 1) - n t⁻¹`, and hence `n t² - (2 n + 1) t + n`
as an Alexander polynomial.

## Main results

* `Knot.IsSphereSeifertMatrix.isAlexanderPolynomial_twist`.
-/

open scoped Manifold LaurentPolynomial
open Metric

namespace Knot

/-- **The Alexander polynomial of the twist matrices.** -/
theorem IsSphereSeifertMatrix.isAlexanderPolynomial_twist
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
    (hS : IsSphereSeifertMatrix K !![-1, 1; 0, n]) :
    Alexander.IsAlexanderPolynomial ↥K.complement
      (LaurentPolynomial.C n * LaurentPolynomial.T 2 -
        LaurentPolynomial.C (2 * n + 1) * LaurentPolynomial.T 1 + LaurentPolynomial.C n) := by
  obtain ⟨⟨Δ, hΔ, hn⟩, h⟩ := exists_det_seifert_eq_mapDomain hS
  have e : Δ = LaurentPolynomial.C (-n) * LaurentPolynomial.T 1 +
      LaurentPolynomial.C (2 * n + 1) * LaurentPolynomial.T 0 +
      LaurentPolynomial.C (-n) * LaurentPolynomial.T (-1) := by
    refine AddMonoidAlgebra.mapDomain_injective (f := fun k : ℤ => 2 * k)
      (fun a b hab => by simpa using hab) ?_
    rw [h Δ hΔ hn, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add,
      LaurentPolynomial.mapDomain_two_mul_C_mul_T, LaurentPolynomial.mapDomain_two_mul_C_mul_T,
      LaurentPolynomial.mapDomain_two_mul_C_mul_T, Matrix.det_fin_two]
    have hT : (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    have h2 : (LaurentPolynomial.T (2 * 1) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T 1 * LaurentPolynomial.T 1 := by
      rw [← LaurentPolynomial.T_add]; rfl
    have h2' : (LaurentPolynomial.T (2 * -1) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) := by
      rw [← LaurentPolynomial.T_add]; rfl
    rw [h2, h2']
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, map_neg, map_zero, map_one, map_add, map_mul,
      map_ofNat, mul_zero, LaurentPolynomial.T_zero]
    linear_combination (2 * LaurentPolynomial.C n + 1) * hT
  refine hΔ.of_associated ?_
  obtain ⟨u, hu⟩ : IsUnit (-(LaurentPolynomial.T 1) : ℤ[T;T⁻¹]) :=
    (LaurentPolynomial.isUnit_T 1).neg
  refine ⟨u, ?_⟩
  rw [hu, e, LaurentPolynomial.T_zero, map_neg]
  have hT : (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hT2 : (LaurentPolynomial.T 2 : ℤ[T;T⁻¹]) =
      LaurentPolynomial.T 1 * LaurentPolynomial.T 1 := by
    rw [← LaurentPolynomial.T_add]; rfl
  rw [hT2]
  linear_combination LaurentPolynomial.C n * hT

end Knot
