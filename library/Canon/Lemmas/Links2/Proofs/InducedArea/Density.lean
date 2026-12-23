/-
The area density of a map into the symmetric product: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Published2.InducedArea.Density

/-!
# The area density of a map into the symmetric product

The proofs lift the two partial derivatives of a map of the plane to tangent vectors of the product
and add up their areas in the factors.  The official density is the value of the induced form on the
partial derivatives, for which the derivative of the quotient map is inverted.  The two densities
agree for every metric, every map and every point.

## Main statement

* `Published2.Links.InducedArea.areaDensity_eq`: the two densities are equal.
-/

open scoped Manifold ContDiff

namespace Published2.Links.InducedArea

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- At a tuple of distinct points the inverse of the derivative of the quotient map lifts tangent
vectors of the symmetric product. -/
theorem mkDeriv_inverse_apply {p : Fin d → S} (hp : Function.Injective p) (v : Fin d → ℂ) :
    mkDeriv p ((mkDeriv p).inverse v) = v := by
  obtain ⟨e, he⟩ : ∃ e : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ), (e : _ →L[ℝ] _) = mkDeriv p :=
    ⟨ContinuousLinearEquiv.ofBijective (mkDeriv p)
      (LinearMap.ker_eq_bot.2 (bijective_mkDeriv hp).1)
      (LinearMap.range_eq_top.2 (bijective_mkDeriv hp).2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply v

/-- The area density of the proofs is the official one. -/
theorem areaDensity_eq
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (u : ℂ → SymmetricProductSpace S d) (z : ℂ) :
    areaDensity g u z = Published2.InducedArea.density g u z := by
  classical
  by_cases h : ∃ p : Fin d → S, Function.Injective p ∧ SymmetricProductSpace.mk p = u z
  · rw [Published2.InducedArea.density, Published2.InducedArea.form, dif_pos h]
    exact areaDensity_eq_of_lift ⟨h.choose_spec.2, h.choose_spec.1,
      mkDeriv_inverse_apply h.choose_spec.1 _, mkDeriv_inverse_apply h.choose_spec.1 _⟩
  · rw [Published2.InducedArea.density, Published2.InducedArea.form, dif_neg h, areaDensity,
      dif_neg]
    rintro ⟨a, ha, hinj, -⟩
    exact h ⟨a.1, hinj, ha⟩

end Published2.Links.InducedArea
