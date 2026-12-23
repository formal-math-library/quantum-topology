import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.ColoredJones.Tail.LowestNormalisation
import Canon.Lemmas.LinkPoly.ChebyshevCable

/-!
# The tail of the vertex sum is the normalised coloured Jones polynomial

For an `A`-adequate diagram the vertex sum of colour `N` is a unit times the power series
`Diagram.PD.vertexTail`.  This series is a polynomial in `q`, the coloured Jones polynomial of
colour `N + 1` divided by its lowest monomial.

## Main results

* `Published3.Links.VertexTail.coe_eq_vertexTail_iff`
-/

open Diagram LaurentPolynomial LinkPoly

namespace Published3.Links.VertexTail

variable {D : PD} {τ : D.Dart → ℤ}

/-- The coloured Jones polynomial normalised at its highest power of `A` is the tail of the vertex
sum in `A ^ (-4)`. -/
theorem topNormalised_coloredJones (o : D.Orientation) (hA : D.IsAAdequate)
    (hτ : CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (N : ℕ) :
    topNormalised (coloredJones D o (N + 1)) =
      PowerSeries.expand 4 (by norm_num) (PD.vertexTail τ N) :=
  (LinkPoly.topNormalised_coloredJones D o N).trans (PD.topNormalised_decoratedBracket hτ hA N)

/-- The lowest normalisation of a Laurent polynomial is the one at its highest power of `A`. -/
theorem topNormalised_of_isLowestNormalisation {f : ℤ[T;T⁻¹]} {J : Polynomial ℤ}
    (h : IsLowestNormalisation (toRatFunc f) J) :
    topNormalised f = PowerSeries.expand 4 (by norm_num) (J : PowerSeries ℤ) := by
  obtain ⟨h0, ε, m, hJ⟩ := h
  have hf : f = C (ε : ℤ) * T m * J.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (T (-4)) := by
    refine toRatFunc_inj.1 (hJ.trans ?_)
    rw [map_mul, map_mul, toRatFunc_C, toRatFunc_T, Polynomial.hom_eval₂, toRatFunc_T,
      RingHom.ext_int (toRatFunc.comp (Int.castRingHom ℤ[T;T⁻¹])) (Int.castRingHom (RatFunc ℚ))]
  rw [hf, topNormalised_C_mul_T_mul]
  refine topNormalised_eq_of_coeff (M := 0) 1 ?_ fun i => ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_expand]
    simp [h0]
  · rw [zero_sub, coeff_eval₂_T_neg_four, Units.val_one, one_mul]

/-- **The tail of the vertex sum** of an `A`-adequate diagram is a polynomial, namely the coloured
Jones polynomial divided by its lowest monomial. -/
theorem coe_eq_vertexTail_iff (o : D.Orientation) (hA : D.IsAAdequate)
    (hτ : CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (N : ℕ)
    (J : Polynomial ℤ) : (J : PowerSeries ℤ) = PD.vertexTail τ N ↔
      IsLowestNormalisation (toRatFunc (coloredJones D o (N + 1))) J := by
  have key : ∀ p : Polynomial ℤ, (p : PowerSeries ℤ) = PD.vertexTail τ N →
      IsLowestNormalisation (toRatFunc (coloredJones D o (N + 1))) p := fun p hp =>
    isLowestNormalisation_of_topNormalised (hp ▸ topNormalised_coloredJones o hA hτ N) (by
      rw [← Polynomial.coeff_coe, hp, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PD.constantCoeff_vertexTail (PD.IsStateTurning.of_isTurning D hτ) hA])
  refine ⟨key J, fun hJ => ?_⟩
  have h := (topNormalised_of_isLowestNormalisation hJ).symm.trans
    (topNormalised_coloredJones o hA hτ N)
  ext j
  have := congrArg (PowerSeries.coeff (4 * j)) h
  rwa [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul] at this

end Published3.Links.VertexTail
