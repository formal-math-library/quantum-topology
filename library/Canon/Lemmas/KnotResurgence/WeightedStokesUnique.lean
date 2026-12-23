import Canon.KnotResurgence.WeightedJump
import Canon.Lemmas.KnotResurgence.SingularPoints
import Canon.Lemmas.KnotResurgence.StokesChains
import Canon.Lemmas.KnotResurgence.StokesUnique

/-!
# When the Stokes matrices of transseries with powers of `τ` are unique

Transseries `exp (V_σ / (2 π i τ)) τ^(v σ) φ_σ` have Stokes constants on the rays of each
half-plane, and a Stokes matrix composed of these.  If the series `τ^(v σ) φ_σ` with congruent
exponents are linearly independent, the transseries have only one Stokes matrix for each half-plane.
With one common power the series `φ_σ` themselves have to be independent
(`Resurgence.StokesUnique.linearIndependent_powerCoeff`).

## Main results

* `Resurgence.ExponentialFamily.hasWeightedUpperJump_iff`,
  `Resurgence.ExponentialFamily.hasWeightedLowerJump_iff`: the only Stokes matrices.
-/

open Complex Filter Set PowerSeries
open scoped Real Topology

noncomputable section

namespace Resurgence.ExponentialFamily

open StokesUnique StatementNotions

variable {J : Type*} {F : ExponentialFamily J} {S : J → J → ℤ → ℂ} {v : J → ℂ} {θ : ℝ}

/-- Constants of the transseries on the rays of the upper half-plane give the jumps of the series
with their powers. -/
theorem _root_.StatementNotions.IsUpperWeightedStokesData.hasRayJump
    (hS : IsUpperWeightedStokesData F v S) (hθ : θ ∈ Ico 0 π) :
    F.HasRayJump (F.powerWeight 0 v S) θ := by
  obtain ⟨r, hr, h⟩ := hS.2.2 θ hθ
  filter_upwards [eventually_gt_atTop r⁻¹] with u hu
  have hu0 : 0 < u := (inv_pos.2 hr).trans hu
  obtain ⟨upper, lower, h1, h2⟩ := h u⁻¹ ⟨inv_pos.2 hu0, inv_lt_of_inv_lt₀ hr hu⟩
  have hp (w : ℂ) : ((u⁻¹ : ℝ) * Circle.exp θ : ℂ) ^ w = rayPow θ w u := by
    rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (inv_pos.2 hu0).ne')
      (Circle.coe_ne_zero _)), log_ofReal_mul (inv_pos.2 hu0) (Circle.coe_ne_zero _),
      Circle.coe_exp, log_exp (by simpa using by linarith [hθ.1, Real.pi_pos])
      (by simpa using hθ.2.le), Real.log_inv, rayPow, ofReal_neg]
    ring_nf
  refine ⟨upper, lower, ray_inv u θ ▸ h1, fun σ => ?_⟩
  refine (hasSum_mul_left_iff (a₂ := rayPow θ (v σ) u) (exp_ne_zero _)).1 ?_
  refine (hp (v σ) ▸ h2 σ).congr_fun fun p => ?_
  have h3 := rayPow_add θ (v σ) (v p.1.1 - v σ) u
  rw [add_sub_cancel] at h3
  rw [powerWeight_ray ⟨hθ.1, by linarith [hθ.2]⟩ hu0, hp, jumpWeight, ← ray_inv, div_inv_eq_mul,
    neg_mul, h3]
  ring

/-- Constants of the transseries on the rays of the lower half-plane give the jumps of the series
with their powers. -/
theorem IsLowerWeightedStokesData.hasRayJump (hS : F.IsLowerWeightedStokesData v S)
    (hθ : θ ∈ Ico π (2 * π)) : F.HasRayJump (F.powerWeight π v S) θ := by
  obtain ⟨r, hr, h⟩ := hS.2.2 θ hθ
  filter_upwards [eventually_gt_atTop r⁻¹] with u hu
  have hu0 : 0 < u := (inv_pos.2 hr).trans hu
  obtain ⟨upper, lower, h1, h2⟩ := h u⁻¹ ⟨inv_pos.2 hu0, inv_lt_of_inv_lt₀ hr hu⟩
  have hp (w : ℂ) : cexp (w * (Real.log u⁻¹ + θ * I)) = rayPow θ w u := by
    rw [Real.log_inv, rayPow, ofReal_neg, neg_add_eq_sub]
  refine ⟨upper, lower, ray_inv u θ ▸ h1, fun σ => ?_⟩
  have h3 := h2 σ
  simp only [hp, ← mul_sub] at h3
  have h0 : rayPow θ (v σ) u ≠ 0 := exp_ne_zero _
  refine (hasSum_mul_left_iff (mul_ne_zero (exp_ne_zero _) h0)).1 (h3.congr_fun fun p => ?_)
  have h4 := rayPow_add θ (v σ) (v p.1.1 - v σ) u
  have h5 := F.exp_mul_exp_neg_singularPoint_div σ p.1.1 p.1.2 ((u⁻¹ : ℝ) * Circle.exp θ)
  rw [add_sub_cancel] at h4
  rw [neg_mul_eq_neg_mul, neg_mul_eq_neg_mul, ← ray_inv, div_inv_eq_mul _ (_ * _),
    neg_mul (F.singularPoint _ _ _)] at h5
  rw [powerWeight_ray ⟨hθ.1, by linarith [hθ.2]⟩ hu0, jumpWeight, h4, ← ray_inv]
  linear_combination S σ p.1.1 p.1.2 * lower p.1.1 * rayPow θ (v σ) u *
    rayPow θ (v p.1.1 - v σ) u * h5

variable {A B C : ℝ} [Finite J] (hA0 : 0 ≤ A)
  (hF : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
      ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
    ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
      ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
        AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))
  (hSb : ∀ a b k, ‖S a b k‖ ≤ C * Real.exp (B * |(k : ℝ)|))
  (hind : ∀ σ, LinearIndependent ℂ fun σ' : {σ' // ∃ k, F.singularPoint σ σ' k = 0} =>
    powerCoeff (v σ') (F.series σ'))

include hA0 hF hSb hind

/-- **The only Stokes matrix `S⁺`.**  Let the Borel transforms of a finite family have one
exponential type in all sectors without singular points, let the transseries have constants `S` of
at most exponential growth on the rays of the upper half-plane, and let the series `τ^(v σ) φ_σ`
with congruent exponents be linearly independent.  Then the matrix composed of `S` is the only
one. -/
theorem hasWeightedUpperJump_iff (hS : IsUpperWeightedStokesData F v S) {M : J → J → ℤ → ℂ} :
    F.HasWeightedUpperJump v M ↔ M = F.upperStokesMatrix S := by
  refine ⟨fun ⟨S', hS', hM⟩ => hM.trans ?_, fun h => ⟨S, hS, h⟩⟩
  refine StokesChains.stokesMatrix_congr F fun a b k hk => ?_
  rw [upperHalf_eq_rays, ← zero_add π] at hk
  exact eq_of_hasRayJump hA0 hF Real.sin_zero hSb (fun θ hθ => hS.hasRayJump (by simpa using hθ))
    (fun θ hθ => hS'.hasRayJump (by simpa using hθ)) hind hk

/-- **The only Stokes matrix `S⁻`**, under the same conditions on the rays of the lower
half-plane. -/
theorem hasWeightedLowerJump_iff (hS : F.IsLowerWeightedStokesData v S) {M : J → J → ℤ → ℂ} :
    F.HasWeightedLowerJump v M ↔ M = F.lowerStokesMatrix S := by
  refine ⟨fun ⟨S', hS', hM⟩ => hM.trans ?_, fun h => ⟨S, hS, h⟩⟩
  refine StokesChains.stokesMatrix_congr F fun a b k hk => ?_
  rw [lowerHalf_eq_rays, two_mul] at hk
  exact eq_of_hasRayJump hA0 hF Real.sin_pi hSb (fun θ hθ => hS.hasRayJump (by rwa [two_mul]))
    (fun θ hθ => hS'.hasRayJump (by rwa [two_mul])) hind hk

end Resurgence.ExponentialFamily
