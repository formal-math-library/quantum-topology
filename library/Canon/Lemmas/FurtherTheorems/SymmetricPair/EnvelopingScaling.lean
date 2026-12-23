/-
The action of a character on an enveloping algebra.
-/
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreAutomorphism

/-!
# The action of a character on `U(𝔤)`

* `FurtherTheorems.SymmetricPair.exists_algEquiv_scale`: nonzero scalars `s_i` give an automorphism of
  `U(𝔤)` with `e_i ↦ s_i e_i`, `f_i ↦ s_i⁻¹ f_i` and `h_i ↦ h_i`.
-/

namespace FurtherTheorems.SymmetricPair

open QuantumGroup CartanDatum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I]

/-- Nonzero scalars `s_i` give an automorphism of the enveloping algebra that multiplies `e_i` by
`s_i` and `f_i` by `s_i⁻¹` and fixes `h_i`. -/
theorem exists_algEquiv_scale (C : CartanDatum I) (s : I → ℂ) (hs : ∀ i, s i ≠ 0) :
    ∃ σ : C.Enveloping ≃ₐ[ℂ] C.Enveloping, ∀ i,
      σ (Enveloping.e C i) = s i • Enveloping.e C i ∧
      σ (Enveloping.f C i) = (s i)⁻¹ • Enveloping.f C i ∧
      σ (Enveloping.h C i) = Enveloping.h C i := by
  have key (t : I → ℂ) (ht : ∀ i, t i ≠ 0) : ∃ σ : C.Enveloping →ₐ[ℂ] C.Enveloping, ∀ i,
      σ (Enveloping.e C i) = t i • Enveloping.e C i ∧
      σ (Enveloping.f C i) = (t i)⁻¹ • Enveloping.f C i ∧
      σ (Enveloping.h C i) = Enveloping.h C i := by
    obtain ⟨a, ha⟩ := C.exists_lieHom_scale t ht
    let g : Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ C.Enveloping :=
      (UniversalEnvelopingAlgebra.ι ℂ).comp a
    have hg (x) : UniversalEnvelopingAlgebra.lift ℂ g (UniversalEnvelopingAlgebra.ι ℂ x) =
        UniversalEnvelopingAlgebra.ι ℂ (a x) := UniversalEnvelopingAlgebra.lift_ι_apply ℂ g x
    refine ⟨UniversalEnvelopingAlgebra.lift ℂ g, fun i ↦ ⟨?_, ?_, ?_⟩⟩
    · exact (hg _).trans ((congrArg _ (ha i).1).trans (map_smul _ _ _))
    · exact (hg _).trans ((congrArg _ (ha i).2.1).trans (map_smul _ _ _))
    · exact (hg _).trans (congrArg _ (ha i).2.2)
  have inv {t u : I → ℂ} (h : ∀ i, t i * u i = 1) {σ ρ : C.Enveloping →ₐ[ℂ] C.Enveloping}
      (hσ : ∀ i, σ (Enveloping.e C i) = t i • Enveloping.e C i ∧
        σ (Enveloping.f C i) = (t i)⁻¹ • Enveloping.f C i ∧
        σ (Enveloping.h C i) = Enveloping.h C i)
      (hρ : ∀ i, ρ (Enveloping.e C i) = u i • Enveloping.e C i ∧
        ρ (Enveloping.f C i) = (u i)⁻¹ • Enveloping.f C i ∧
        ρ (Enveloping.h C i) = Enveloping.h C i) : σ.comp ρ = AlgHom.id ℂ _ := by
    refine AlgHom.ext_of_adjoin_eq_top (Enveloping.adjoin_generators C) ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp [(hσ i).1, (hρ i).1, smul_smul, mul_comm (u i), h i]
    · simp [(hσ i).2.1, (hρ i).2.1, smul_smul, ← mul_inv, mul_comm (u i), h i]
    · simp [(hσ i).2.2, (hρ i).2.2]
  obtain ⟨σ, hσ⟩ := key s hs
  obtain ⟨ρ, hρ⟩ := key s⁻¹ fun i ↦ inv_ne_zero (hs i)
  exact ⟨AlgEquiv.ofAlgHom σ ρ (inv (fun i ↦ mul_inv_cancel₀ (hs i)) hσ hρ)
    (inv (fun i ↦ inv_mul_cancel₀ (hs i)) hρ hσ), hσ⟩

end FurtherTheorems.SymmetricPair
