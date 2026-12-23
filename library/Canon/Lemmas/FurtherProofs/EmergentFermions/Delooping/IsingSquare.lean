import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points

/-!
# The square of the simple object of charge one

## Main results

* `FurtherProofs.EmergentFermions.FermionLines.IsIsing.nonempty_iso`: an Ising category has one
  simple object of charge one.
* `FurtherProofs.EmergentFermions.FermionLines.IsIsing.nonempty_retract`: the unit is a retract of
  its square.
-/

universe v u

open CategoryTheory MonoidalCategory Limits HigherFusion

namespace FurtherProofs.EmergentFermions.FermionLines.IsIsing

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] {F : FermionLines M}

/-- Simple objects of charge one are isomorphic. -/
theorem nonempty_iso (hF : F.IsIsing) {σ τ : M} (hσ : F.HasCharge 1 σ) (hs : Simple σ)
    (hτ : F.HasCharge 1 τ) (ht : Simple τ) : Nonempty (σ ≅ τ) := by
  obtain ⟨ρ, -, -, h⟩ := hF
  have key {X : M} (hX : F.HasCharge 1 X) (hs : Simple X) : Nonempty (X ≅ ρ) :=
    (h X hs).resolve_left fun ⟨a, ⟨i⟩⟩ => absurd
      (hX.eq ((F.hasCharge_line a).of_retract (.ofIso i)) (Simple.not_isZero _)) one_ne_zero
  exact (key hσ hs).elim fun i => (key hτ ht).elim fun j => ⟨i ≪≫ j.symm⟩

/-- The unit is a retract of the square of a simple object of charge one. -/
theorem nonempty_retract [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M] (hF : F.IsIsing) {σ : M}
    (hσ : F.HasCharge 1 σ) (hs : Simple σ) : Nonempty (Retract (𝟙_ M) (σ ⊗ σ)) := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  have := (TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian ℂ M).1
  let _ := TensorCat.IsMultitensor.rigidCategory ℂ M
  have hd : ¬IsZero σᘁ := fun h => id_nonzero σ <| by
    rw [← cancel_epi (λ_ σ).hom, ← cancel_mono (ρ_ σ).inv]
    simpa [(isZero_tensor_left h σ).eq_zero_of_src (ε_ σ σᘁ)] using
      (ExactPairing.evaluation_coevaluation σ σᘁ).symm
  obtain ⟨S, hS, ⟨r⟩⟩ := exists_simple_retract hd
  obtain ⟨i⟩ := hF.nonempty_iso hσ hs (hσ.of_exactPairing.of_retract r) hS
  have hf : (tensorRightHomEquiv S σ σᘁ (𝟙_ M)).symm (r.i ≫ (λ_ _).inv) ≠ 0 := fun h => by
    have h := congrArg (· ≫ (λ_ _).hom) (((tensorRightHomEquiv S σ σᘁ (𝟙_ M)).symm_apply_eq).1 h)
    have h : r.i = 0 := by simpa [tensorRightHomEquiv] using h
    exact id_nonzero S (by rw [← r.retract, h, zero_comp])
  obtain ⟨s, hs⟩ := exists_section_of_simple hf
  exact ⟨⟨s ≫ i.inv ▷ σ, i.hom ▷ σ ≫ _, by simpa using hs⟩⟩

end FurtherProofs.EmergentFermions.FermionLines.IsIsing
