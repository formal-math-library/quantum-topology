/-
Lescop's coefficient `ζ` of a knot.
-/
import Canon.Lemmas.KnotFloer.PlusCone.AlexanderMoments
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.SphereZeta

/-!
# The coefficient `ζ` of a knot

The coefficient `ζ` of a knot of the 3-sphere is `Γ / 2 - 1 / 24`, where `Γ` is the second
derivative at one of the normalised Alexander polynomial.

## Main results

* `FurtherProofs.IntegralGamma.sphereZeta_knot`
-/

noncomputable section

open AddMonoidAlgebra Casson.IsWalkerInvariant Finset Function Knot Lescop
open scoped Manifold ContDiff LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.RationalSurgery.IntegralGamma

open FurtherProofs.RationalSurgery

@[reducible] private def S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- For a symmetric Laurent polynomial with value one at one `Γ` is the second moment. -/
theorem gamma_eq_sum {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsConwayNormalized Δ) :
    gamma Δ = Δ.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ 2 := by
  have h0 : (Δ.coeff.sum fun _ c => (c : ℚ)) = 1 := by
    have h := (LaurentPolynomial.eval₂_one_eq_sum Δ).symm.trans hΔ.2
    exact_mod_cast congrArg (Int.cast : ℤ → ℚ) h
  have h1 : (Δ.coeff.sum fun a c => (c : ℚ) * (a : ℚ)) = 0 := by
    have h : (Δ.coeff.sum fun a c => (c : ℚ) * (a : ℚ)) =
        -Δ.coeff.sum fun a c => (c : ℚ) * (a : ℚ) := by
      conv_lhs => rw [← hΔ.1, show LaurentPolynomial.invert Δ =
        AddMonoidAlgebra.mapDomain Neg.neg Δ from rfl, AddMonoidAlgebra.mapDomain,
        AddMonoidAlgebra.coeff_ofCoeff,
        Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring]
      rw [← Finsupp.sum_neg]
      exact Finsupp.sum_congr fun a _ => by push_cast; ring
    linarith
  rw [gamma, h0, h1]
  norm_num

/-- The coefficient read from a Laurent polynomial in the variable of a knot. -/
theorem linkZeta_univ_one {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsConwayNormalized Δ) :
    linkZeta univ (mapDomain (fun (j : ℤ) (_ : Fin 1) => (j : ℚ)) Δ) =
      gamma Δ / 2 - 1 / 24 := by
  rw [linkZeta, card_fin, if_pos rfl, expCoeff, AddMonoidAlgebra.mapDomain,
    AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun v a b => by push_cast; ring, gamma_eq_sum hΔ,
    Finsupp.sum, Finsupp.sum, sum_div]
  refine congrArg (· - _) (sum_congr rfl fun j _ => ?_)
  simp [mul_div_assoc]

/-- **`ζ` of a knot** is `Γ / 2 - 1 / 24`. -/
theorem sphereZeta_knot {K : Link (𝓡 3) S3 1} {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    sphereZeta K = gamma Δ / 2 - 1 / 24 := by
  obtain ⟨M, e, F, hM, hl, hF, hz⟩ := isZeta_sphereZeta K
  obtain rfl : M.sublink Fin.castSuccEmb = K := Link.ext hM
  have hu : univ.map (Fin.castSuccEmb (n := 1)) = {0} := rfl
  obtain ⟨p, hp, hFp⟩ := (hF.2 {0} (singleton_nonempty _)).exists_of_map_eq hu
  have ht := F.total 0
  rw [hFp, sum_coeff_mapDomain] at ht
  rw [← hz, hu, PotentialFamily.zeta, hFp, ← hu, linkZeta_mapDomain_extend,
    ← linkZeta_univ_one hΔ.2]
  refine congrArg _ ((eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomial
    (isSymmetrizedAlexanderPolynomial_knot hΔ) hp).resolve_right fun h => ?_)
  rw [h, total_neg, total_knot hΔ.2.2] at ht
  omega

/-- `ζ` of the unknot. -/
theorem sphereZeta_unknot : sphereZeta unknot.toSphere = -1 / 24 := by
  have h := (Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff 1).2 rfl
  rw [sphereZeta_knot h, gamma_eq_sum h.2, one_def, coeff_single,
    Finsupp.sum_single_index (by simp)]
  norm_num

end FurtherProofs.RationalSurgery.IntegralGamma

end
