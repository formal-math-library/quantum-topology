/-
Transitivity of Legendrian isotopy of tori in the unit cotangent bundle of the three-sphere.
-/
import Canon.Knot.ConormalTorus
import Canon.Lemmas.Manifold.TorusIsotopy

/-!
# Legendrian isotopy of tori is transitive

A Legendrian embedding stays one after a change of parameter, so two Legendrian isotopies run one
after the other by `Manifold.exists_torus_isotopy_trans`.

## Main results

* `Knot.LegendrianIsotopic.trans`: Legendrian isotopy is transitive.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- A Legendrian embedding composed with an injective smooth map of the torus with injective
differentials is one. -/
theorem IsLegendrianEmbedding.comp
    {φ : Circle × Circle → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hφ : IsLegendrianEmbedding φ) {σ : Circle × Circle → Circle × Circle}
    (hσ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ σ) (hinj : Function.Injective σ)
    (hd : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) σ x)) :
    IsLegendrianEmbedding (φ ∘ σ) := by
  have hchain : ∀ x, mfderiv ((𝓡 1).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (φ ∘ σ) x =
      (mfderiv ((𝓡 1).prod (𝓡 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) φ (σ x)).comp
        (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) σ x) := fun x =>
    mfderiv_comp x ((hφ.1 _).mdifferentiableAt (by simp)) ((hσ x).mdifferentiableAt (by simp))
  refine ⟨hφ.1.comp hσ, fun x => hφ.2.1 (σ x), hφ.2.2.1.comp hinj, fun x => ?_, fun x v => ?_⟩
  · rw [hchain]
    exact (hφ.2.2.2.1 (σ x)).comp (hd x)
  · rw [hchain]
    exact hφ.2.2.2.2 (σ x) _

/-- Legendrian isotopy of tori is transitive. -/
theorem LegendrianIsotopic.trans
    {A B C : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))} (h : LegendrianIsotopic A B)
    (h' : LegendrianIsotopic B C) : LegendrianIsotopic A C := by
  obtain ⟨Φ, hΦ, hΦL, rfl, hΦ1⟩ := h
  obtain ⟨Ψ, hΨ, hΨL, hΨ0, rfl⟩ := h'
  exact Manifold.exists_torus_isotopy_trans (P := IsLegendrianEmbedding)
    (fun φ h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩) (fun φ σ h => h.comp) hΦ hΨ hΦL hΨL
    (hΨ0.trans hΦ1.symm)

end Knot

end
