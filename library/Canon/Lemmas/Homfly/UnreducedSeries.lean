/-
The unreduced HOMFLY series as the only invariant with its skein relation.
-/
import Canon.Homfly.SeriesExpansion
import Canon.Lemmas.SkeinInduction.KinkBall

/-!
# The unreduced HOMFLY series and its skein relation

The unreduced HOMFLY-PT invariant is usually introduced as the only invariant of oriented links with
the value `(a⁻¹ - a) / (q⁻¹ - q)` on the unknot and `a⁻¹ P(L₊) - a P(L₋) = (q⁻¹ - q) P(L₀)`.

## Main result

* `Homfly.eq_unreducedSeries_iff`: these properties determine `Homfly.unreducedSeries`.
-/

open scoped Manifold
open LaurentPolynomial (T)

namespace Homfly

/-- **The HOMFLY-PT invariant by its two properties.**  An invariant `P` of oriented links with
values in `ℤ[a, a⁻¹]((q))` has the value `(a⁻¹ - a) / (q⁻¹ - q)` on the unknot and satisfies
`a⁻¹ P(L₊) - a P(L₋) = (q⁻¹ - q) P(L₀)` on every skein triple if and only if it is
`unreducedSeries`. -/
theorem eq_unreducedSeries_iff {P : ∀ n : ℕ,
      Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
        LaurentSeries (LaurentPolynomial ℤ)} :
    P = (fun _ L => unreducedSeries L) ↔
      (∀ n (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        L.Equivalent L' → P n L = P n L') ∧
      (HahnSeries.single (-1) 1 - HahnSeries.single 1 1) * P 0 Knot.unknot.toSphere =
        HahnSeries.C (T (-1) - T 1) ∧
      ∀ (n m : ℕ) (Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
        (L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ),
        Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Lp Lm L0 →
          HahnSeries.C (T (-1)) * P n Lp - HahnSeries.C (T 1) * P n Lm =
            (HahnSeries.single (-1) 1 - HahnSeries.single 1 1) * P m L0 := by
  have hH := Classical.choose_spec exists_isHomflyPolynomial_laurent
  have h1 {n : ℕ} {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
      (h : L.Equivalent L') : unreducedSeries L = unreducedSeries L' := by
    rw [unreducedSeries, unreducedSeries, reducedSeries, reducedSeries,
      show polynomial L = polynomial L' from hH.1 n L L' h]
  have h2 : (HahnSeries.single (-1) 1 - HahnSeries.single 1 1) *
      unreducedSeries Knot.unknot.toSphere = HahnSeries.C (T (-1) - T 1) := by
    rw [unreducedSeries, reducedSeries, show polynomial Knot.unknot.toSphere = 1 from hH.2.1,
      map_one (LaurentPolynomial.eval₂ HahnSeries.C qInvSubQ), mul_one, mul_left_comm]
    exact (congrArg _ qInvSubQ.mul_inv).trans (mul_one _)
  have h3 {n m : ℕ}
      {Lp Lm : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
      {L0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
      (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Lp Lm L0) :
      HahnSeries.C (T (-1)) * unreducedSeries Lp - HahnSeries.C (T 1) * unreducedSeries Lm =
        (HahnSeries.single (-1) 1 - HahnSeries.single 1 1) * unreducedSeries L0 := by
    have h0 : .C (T (-1)) * polynomial Lp - .C (T 1) * polynomial Lm = T 1 * polynomial L0 := by
      have e := hH.2.2.1 n m Lp Lm L0 h
      rw [inv_inv] at e
      exact e
    have e := congrArg (LaurentPolynomial.eval₂ (S := LaurentSeries (LaurentPolynomial ℤ))
      HahnSeries.C qInvSubQ) h0
    simp only [map_sub, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      zpow_one] at e
    change _ = qInvSubQ.val * _
    simp only [unreducedSeries, reducedSeries]
    linear_combination (HahnSeries.C (T (-1) - T 1) * (qInvSubQ⁻¹).val) * e
  have hz : IsLeftRegular (HahnSeries.single (-1) 1 - HahnSeries.single 1 1 :
      LaurentSeries (LaurentPolynomial ℤ)) := qInvSubQ.isUnit.isRegular.left
  constructor
  · rintro rfl
    exact ⟨fun n L L' h => h1 h, h2, fun n m Lp Lm L0 h => h3 h⟩
  · rintro ⟨hP, hu, hs⟩
    funext n L
    exact Knot.skein_unique_ball_toSphere ((LaurentPolynomial.isUnit_T _).map HahnSeries.C)
      ((LaurentPolynomial.isUnit_T _).map HahnSeries.C) hz (F := P)
      (G := fun _ L => unreducedSeries L) (fun n K K' h => hP n K K' h.equivalent)
      (fun n K K' h => h1 h.equivalent) hs (fun n m Lp Lm L0 h => h3 h) (hz (hu.trans h2.symm)) n L

end Homfly
