import Canon.Lemmas.APolynomial.FigureEight
import Canon.Lemmas.Braid.FigureEightLongitude
import Canon.Published2.FigureEightGroup

/-!
# Presentations of the group of the figure-eight knot

The Artin presentation of the group of the figure-eight knot, read off the closed braid
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, and its presentation with two generators give isomorphic groups, with the same
meridian and the same longitude.

## Main results

* `Published2.Links.Knot.exists_artinGrp_mulEquiv`
-/

namespace Published2.Links.Knot

open APolynomial.FigureEightArtin (ArtinGrp)
open Published2.FigureEightGroup (a b longitude)

/-- The defining relation of the presentation with two generators. -/
private theorem relation : b⁻¹ * a * b * a⁻¹ * b * a = a * b⁻¹ * a * b := by
  have h : a * b * a⁻¹ * b * a = b * a * b⁻¹ * a * b :=
    mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl))
  simpa [mul_assoc] using congrArg (b⁻¹ * ·) h

/-- **The groups of the figure-eight knot agree.** An isomorphism from the group with the Artin
presentation `APolynomial.FigureEightArtin.ArtinGrp` to `Published2.FigureEightGroup` sends the
generators `x₀` and `x₂` to the generators `a` and `b`, `x₁` to `a b a⁻¹` and the longitude
`Braid.figureEightLongitude` to the longitude. -/
theorem exists_artinGrp_mulEquiv :
    ∃ e : ArtinGrp ≃* FigureEightGroup, e (PresentedGroup.of 0) = a ∧
      e (PresentedGroup.of 1) = a * b * a⁻¹ ∧ e (PresentedGroup.of 2) = b ∧
        e Braid.figureEightLongitude = longitude := by
  let f : ArtinGrp →* FigureEightGroup :=
    (FigureEightPresentation.lift b a relation).comp
      (PresentedGroup.toGroup APolynomial.FigureEightArtin.lift_artinRelator)
  have f₀ : f (PresentedGroup.of 0) = a := by
    simp [f, FigureEightPresentation.lift_b]
  have f₁ : f (PresentedGroup.of 1) = a * b * a⁻¹ := by
    simp [f, FigureEightPresentation.lift_a, FigureEightPresentation.lift_b]
  have f₂ : f (PresentedGroup.of 2) = b := by
    simp [f, FigureEightPresentation.lift_a]
  let g : FigureEightGroup →* ArtinGrp :=
    PresentedGroup.toGroup (f := ![PresentedGroup.of 0, PresentedGroup.of 2]) (by
      rintro _ rfl
      have h := congrArg (PresentedGroup.of 2 * ·)
        APolynomial.FigureEightArtin.two_generator_relation
      simp only [Published2.FigureEightGroup.relator, map_mul, map_inv, FreeGroup.lift_apply_of,
        mul_inv_eq_one]
      simpa [mul_assoc] using h)
  have g₀ : g a = PresentedGroup.of 0 := PresentedGroup.toGroup.of _
  have g₁ : g b = PresentedGroup.of 2 := PresentedGroup.toGroup.of _
  refine ⟨f.toMulEquiv g (PresentedGroup.ext fun i => ?_) (PresentedGroup.ext fun i => ?_),
    f₀, f₁, f₂, ?_⟩
  · fin_cases i
    · simp [f₀, g₀]
    · exact (congrArg g f₁).trans (by simp [g₀, g₁, APolynomial.FigureEightArtin.of_one_eq])
    · simp [f₂, g₁]
  · fin_cases i
    · exact (congrArg f g₀).trans f₀
    · exact (congrArg f g₁).trans f₂
  · -- the words of the two longitudes differ by the relation
    have h : a * b * a⁻¹ * b⁻¹ * a = b * a⁻¹ * b⁻¹ * a * b := by
      refine (mul_inv_eq_one.1 ?_).symm
      trans b * a⁻¹ * (b⁻¹ * a * b * a⁻¹ * b * a * (a * b⁻¹ * a * b)⁻¹) * (b * a⁻¹)⁻¹
      · group
      · rw [relation, mul_inv_cancel, mul_one, mul_inv_cancel]
    change f Braid.figureEightLongitude = longitude
    simp only [Braid.figureEightLongitude, map_mul, map_inv, f₀, f₁, f₂]
    rw [h, longitude, pow_two]
    group

end Published2.Links.Knot
