/-
Stokes matrices of transseries with powers of the variable as ordered products.
-/
import Canon.KnotResurgence.WeightedJump
import Canon.Lemmas.KnotResurgence.StokesProduct

/-!
# Stokes matrices of transseries with powers of `τ` are ordered products

* `Resurgence.ExponentialFamily.hasWeightedUpperJump_iff_orderedProduct`,
  `hasWeightedLowerJump_iff_orderedProduct`: the Stokes matrices of the two half-planes are the
  **ordered products of the Stokes automorphisms of their rays**.
-/

open Filter Set

open scoped Real

namespace Resurgence.ExponentialFamily

variable {J : Type*} [Fintype J] (F : ExponentialFamily J) {w : J → ℂ} {M : J → J → ℤ → ℂ}

open Classical in
/-- **The Stokes matrix `S⁺` of transseries with powers of `τ` is the ordered product of their
Stokes automorphisms** `A θ = 1 + ∑ S_σσ'^(k) q̃^k E_σσ'` over the rays of the upper half-plane, the
larger directions to the left, for Stokes constants `S` of these transseries. -/
theorem hasWeightedUpperJump_iff_orderedProduct :
    F.HasWeightedUpperJump w M ↔ ∃ S, StatementNotions.IsUpperWeightedStokesData F w S ∧
      ∃ A : Ico 0 π → Matrix J J (LaurentSeries ℂ),
        (∀ θ σ σ' k, (A θ σ σ').coeff k = (if σ = σ' ∧ k = 0 then 1 else 0) +
          if ∃ t : ℝ, 0 < t ∧ F.singularPoint σ σ' k = t * Circle.exp θ then S σ σ' k else 0) ∧
        ∀ σ σ' n, ∀ᶠ Θ : Finset (Ico 0 π) in atTop,
          M σ σ' n = (((Θ.sort (· ≥ ·)).map A).prod σ σ').coeff n := by
  refine exists_congr fun S => and_congr_right fun _ => ⟨?_, fun ⟨A, hA, h⟩ => ?_⟩
  · rintro rfl
    exact F.upperStokesMatrix_eq_orderedProduct S
  · obtain ⟨B, hB, h'⟩ := F.upperStokesMatrix_eq_orderedProduct S
    obtain rfl : A = B := funext fun θ => Matrix.ext fun σ σ' => HahnSeries.ext <| funext fun k =>
      (hA θ σ σ' k).trans (hB θ σ σ' k).symm
    ext σ σ' n
    obtain ⟨Θ, h1, h2⟩ := ((h σ σ' n).and (h' σ σ' n)).exists
    exact h1.trans h2.symm

open Classical in
/-- **The Stokes matrix `S⁻` of transseries with powers of `τ` is the ordered product of their
Stokes automorphisms** `A θ = 1 + ∑ S_σσ'^(k) q̃^k E_σσ'`, with Laurent series in `q̃⁻¹` as entries,
over the rays of the lower half-plane, the larger directions to the left, for Stokes constants `S`
of these transseries. -/
theorem hasWeightedLowerJump_iff_orderedProduct :
    F.HasWeightedLowerJump w M ↔ ∃ S, F.IsLowerWeightedStokesData w S ∧
      ∃ A : Ico π (2 * π) → Matrix J J (LaurentSeries ℂ),
        (∀ θ σ σ' k, (A θ σ σ').coeff (-k) = (if σ = σ' ∧ k = 0 then 1 else 0) +
          if ∃ t : ℝ, 0 < t ∧ F.singularPoint σ σ' k = t * Circle.exp θ then S σ σ' k else 0) ∧
        ∀ σ σ' n, ∀ᶠ Θ : Finset (Ico π (2 * π)) in atTop,
          M σ σ' n = (((Θ.sort (· ≥ ·)).map A).prod σ σ').coeff (-n) := by
  refine exists_congr fun S => and_congr_right fun _ => ⟨?_, fun ⟨A, hA, h⟩ => ?_⟩
  · rintro rfl
    exact F.lowerStokesMatrix_eq_orderedProduct S
  · obtain ⟨B, hB, h'⟩ := F.lowerStokesMatrix_eq_orderedProduct S
    obtain rfl : A = B := funext fun θ => Matrix.ext fun σ σ' => HahnSeries.ext <| funext fun k =>
      neg_neg k ▸ (hA θ σ σ' (-k)).trans (hB θ σ σ' (-k)).symm
    ext σ σ' n
    obtain ⟨Θ, h1, h2⟩ := ((h σ σ' n).and (h' σ σ' n)).exists
    exact h1.trans h2.symm

end Resurgence.ExponentialFamily
