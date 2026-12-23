import Canon.KZ.Associator

/-!
# The Knizhnik–Zamolodchikov associator connects the two normalised solutions

## Main result

* `KZ.eq_phi_iff_forall_eq_mul`.
-/

namespace KZ

open KZAssociator

/-- **The Knizhnik–Zamolodchikov associator**: for the solutions `G₀` and `G₁` of the reduced
Knizhnik–Zamolodchikov equation that are normalised at `0` and at `1`, the series `KZ.phi` is the
only series `Φ` with `G₀ = G₁ Φ` on the domain `|z| < 1`, `|z - 1| < 1`. -/
theorem eq_phi_iff_forall_eq_mul
    {G₀ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} (h₀ : IsSolutionAtZero G₀)
    (h₁ : IsSolutionAtOne G₁) {Φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))} :
    Φ = phi ↔ ∀ z ∈ lens, G₀ z = G₁ z * Φ := by
  have hphi : phi = kzPhi (letter (0 : Fin 2)) (letter 1) := by
    rw [phi, exists_isSolutionAtZero.choose_spec.1.eq_kzG0 half_mem_lens,
      exists_isSolutionAtOne.choose_spec.1.eq_kzG1 half_mem_lens]
    exact inverse_kzG1_mul_kzG0 _ _ half_mem_lens
  constructor
  · rintro rfl z hz
    rw [h₀.eq_kzG0 hz, h₁.eq_kzG1 hz, hphi]
    exact kzG0_eq_kzG1_mul_kzPhi _ _ hz
  · intro h
    have hu : IsUnit (G₁ 2⁻¹) := by
      rw [h₁.eq_kzG1 half_mem_lens]
      exact GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_kzG1 _ _ _)
    refine hu.mul_left_cancel ((h _ half_mem_lens).symm.trans ?_)
    rw [h₀.eq_kzG0 half_mem_lens, h₁.eq_kzG1 half_mem_lens, hphi]
    exact kzG0_eq_kzG1_mul_kzPhi _ _ half_mem_lens

end KZ
