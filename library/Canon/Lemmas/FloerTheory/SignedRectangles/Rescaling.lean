/-
Lemmas only: rescaled generators leave the folded ranks alone.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity

/-!
# Rescaled generators

Counts weighted by the ratio of units at their two ends are those in rescaled generators.  So they
are graded and square to zero when the counts are, and their folded complex has the same ranks.

## Main results

* `FloerTheory.SignedRectangles.exists_equiv_foldedDifferential_rescale`: the conjugation.
* `FloerTheory.SignedRectangles.finrank_foldedDifferential_rescale`: the ranks.
-/

open FloerAnalysis.GradedTower Module

noncomputable section

namespace FloerTheory.SignedRectangles

variable {K : Type*} [Field K] {G : Type*} {c c' : G → G → ℤ → K} (ρ : G → Kˣ)

/-- The folded differential of rescaled counts is the conjugate one. -/
theorem exists_equiv_foldedDifferential_rescale [Finite G]
    (hc : ∀ x y n, c' x y n = ρ y * ↑(ρ x)⁻¹ * c x y n) :
    ∃ S : (G →₀ K) ≃ₗ[K] (G →₀ K),
      foldedDifferential c' = S.conj (foldedDifferential c) := by
  classical
  let S : (G →₀ K) ≃ₗ[K] (G →₀ K) :=
    { toFun := fun v => Finsupp.equivFunOnFinite.symm fun x => ρ x * v x
      invFun := fun v => Finsupp.equivFunOnFinite.symm fun x => (↑(ρ x)⁻¹ : K) * v x
      map_add' := fun v w => by ext; simp [mul_add]
      map_smul' := fun a v => by ext; simp [mul_left_comm]
      left_inv := fun v => by ext; simp
      right_inv := fun v => by ext; simp }
  refine ⟨S, Finsupp.lhom_ext fun x r => Finsupp.ext fun y => ?_⟩
  have hS : S.symm (Finsupp.single x r) = Finsupp.single x (↑(ρ x)⁻¹ * r) := by
    ext z
    by_cases h : x = z
    · subst h; simp [S]
    · simp [S, h]
  rw [LinearEquiv.conj_apply_apply, hS, foldedDifferential_single_apply]
  show r * ∑ᶠ n, c' x y n = ρ y * _
  rw [foldedDifferential_single_apply,
    show (∑ᶠ n, c' x y n) = ∑ᶠ n, ((ρ y : K) * ↑(ρ x)⁻¹) * c x y n from finsum_congr (hc x y),
    ← mul_finsum]
  ring

/-- **The folded ranks do not change.** -/
theorem finrank_foldedDifferential_rescale [Finite G]
    (hc : ∀ x y n, c' x y n = ρ y * ↑(ρ x)⁻¹ * c x y n) :
    finrank K (LinearMap.ker (foldedDifferential c')) =
        finrank K (LinearMap.ker (foldedDifferential c)) ∧
      finrank K (LinearMap.range (foldedDifferential c')) =
        finrank K (LinearMap.range (foldedDifferential c)) := by
  have := Fintype.ofFinite G
  obtain ⟨S, hS⟩ := exists_equiv_foldedDifferential_rescale ρ hc
  have hk := (foldedDifferential c).finrank_range_add_finrank_ker
  have hk' := (foldedDifferential c').finrank_range_add_finrank_ker
  have hr : finrank K (LinearMap.range (foldedDifferential c')) =
      finrank K (LinearMap.range (foldedDifferential c)) := by
    rw [hS, LinearEquiv.conj_apply, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq S _
  exact ⟨by omega, hr⟩

/-- The rescaled differential squares to zero when the differential does. -/
theorem foldedDifferential_rescale_sq [Finite G]
    (hc : ∀ x y n, c' x y n = ρ y * ↑(ρ x)⁻¹ * c x y n)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) (v : G →₀ K) :
    foldedDifferential c' (foldedDifferential c' v) = 0 := by
  obtain ⟨S, hS⟩ := exists_equiv_foldedDifferential_rescale ρ hc
  simp [hS, hsq]

/-- Rescaled counts are graded as the counts are. -/
theorem isGradedBy_rescale {M : G → ℤ} (H : IsGradedBy c M)
    (hc : ∀ x y n, c' x y n = ρ y * ↑(ρ x)⁻¹ * c x y n) : IsGradedBy c' M where
  eq_zero_of_neg x y n hn := by rw [hc, H.eq_zero_of_neg x y n hn, mul_zero]
  degree_eq x y n h := H.degree_eq x y n (right_ne_zero_of_mul (hc x y n ▸ h))

end FloerTheory.SignedRectangles

end
