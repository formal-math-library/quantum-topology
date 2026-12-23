/-
The HOMFLY polynomial is the only link invariant with its skein relation.
-/
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PolynomialValues
import Canon.Lemmas.Homfly.UnreducedSeries

/-!
# The HOMFLY polynomial is determined by its skein relation

A function on links is `Homfly.polynomial`, or its expansion `Homfly.reducedSeries` as a Laurent
series, exactly when it is an invariant with the value `1` on the unknot and the skein relation.

## Main results

* `Homfly.isHomflyPolynomial_iff_eq_polynomial`
* `Homfly.eq_reducedSeries_iff`
-/

open scoped Manifold
open LaurentPolynomial (T)

namespace Homfly

/-- **The skein relation determines the HOMFLY polynomial.**  A function `P` on the oriented links
with at least one component takes the same value on equivalent links, is `1` on the unknot and
satisfies `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` exactly when `P L` is the polynomial of `L` for every
`L`. -/
theorem isHomflyPolynomial_iff_eq_polynomial
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)} :
    IsHomflyPolynomial laurentV⁻¹ (T 1) P ↔ P = fun _ L => polynomial L :=
  ⟨fun h => h.ext polynomial_isHomflyPolynomial, fun h => h ▸ polynomial_isHomflyPolynomial⟩

/-- **The reduced HOMFLY-PT invariant by its two properties.**  An invariant `P` of oriented links
with values in `ℤ[a, a⁻¹]((q))` is `1` on the unknot and satisfies
`a⁻¹ P(L₊) - a P(L₋) = (q⁻¹ - q) P(L₀)` on every skein triple if and only if it is
`reducedSeries`. -/
theorem eq_reducedSeries_iff
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentSeries (LaurentPolynomial ℤ)} :
    P = (fun _ L => reducedSeries L) ↔
      (∀ n (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        L.Equivalent L' → P n L = P n L') ∧ P 0 Knot.unknot.toSphere = 1 ∧
      ∀ (n m : ℕ) (Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
        (L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ),
        Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Lp Lm L0 →
          HahnSeries.C (T (-1)) * P n Lp - HahnSeries.C (T 1) * P n Lm =
            (HahnSeries.single (-1) 1 - HahnSeries.single 1 1) * P m L0 := by
  have hu : (HahnSeries.single (-1) 1 - HahnSeries.single 1 1) *
      (HahnSeries.C (T (-1) - T 1) * (qInvSubQ⁻¹).val) = HahnSeries.C (T (-1) - T 1) := by
    rw [mul_left_comm]
    exact (congrArg _ qInvSubQ.mul_inv).trans (mul_one _)
  have h0 : HahnSeries.C (T (-1) - T 1 : LaurentPolynomial ℤ) ≠ (0 : LaurentSeries _) := by
    refine HahnSeries.C_ne_zero (sub_ne_zero.2 fun h => ?_)
    have h1 := coeff_C_mul_T (1 : ℤ) (-1) 1
    rw [h, coeff_C_mul_T] at h1
    norm_num at h1
  have h1 := right_ne_zero_of_mul (hu.trans_ne h0)
  have key : P = (fun _ L => reducedSeries L) ↔
      (fun n L => HahnSeries.C (T (-1) - T 1) * (qInvSubQ⁻¹).val * P n L) =
        fun _ L => unreducedSeries L := by
    simp only [funext_iff, unreducedSeries, mul_right_inj' h1]
  rw [key, eq_unreducedSeries_iff]
  simp only [mul_right_inj' h1]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · rw [← mul_assoc, hu, mul_eq_left₀ h0]
  · refine forall₅_congr fun n m Lp Lm L0 => imp_congr_right fun _ =>
      (Eq.congr ?_ ?_).trans (mul_right_inj' h1) <;> ring

end Homfly
