import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LineExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.OfFermion
import Canon.Lemmas.TensorCat.IsingBraiding

/-!
# An Ising category with crossings

The fermion of an Ising category acts on the third simple object, and the two actions on the square
of this object anticommute. The maps from the unit to the square are invariant up to a sign, which
changes when we reverse the braiding. When they are invariant, there are crossings with the lines of
the fermion.

## Main results

* `FurtherProofs.EmergentFermions.exists_lineCrossing_of_invariant`
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace FurtherProofs.EmergentFermions

section Lines

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {ψ σ : M} {d : ψ ⊗ ψ ≅ 𝟙_ M}
  {hβ : (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ)}

theorem simple_ofFermion (h1 : Simple (𝟙_ M)) (hψ : Simple ψ) (hσ : Simple σ) :
    ∀ i, Simple ((FermionLines.ofFermion d hβ).withObject σ i)
  | some ⟨0, _⟩ => h1
  | some ⟨1, _⟩ => hψ
  | none => hσ

theorem eq_of_nonempty_iso (hψ1 : IsEmpty (ψ ≅ 𝟙_ M)) (hσ1 : IsEmpty (σ ≅ 𝟙_ M))
    (hσψ : IsEmpty (σ ≅ ψ)) : ∀ i j, Nonempty ((FermionLines.ofFermion d hβ).withObject σ i ≅
      (FermionLines.ofFermion d hβ).withObject σ j) → i = j
  | some ⟨0, _⟩, some ⟨0, _⟩, _ => rfl
  | some ⟨0, _⟩, some ⟨1, _⟩, ⟨e⟩ => hψ1.elim e.symm
  | some ⟨0, _⟩, none, ⟨e⟩ => hσ1.elim e.symm
  | some ⟨1, _⟩, some ⟨0, _⟩, ⟨e⟩ => hψ1.elim e
  | some ⟨1, _⟩, some ⟨1, _⟩, _ => rfl
  | some ⟨1, _⟩, none, ⟨e⟩ => hσψ.elim e.symm
  | none, some ⟨0, _⟩, ⟨e⟩ => hσ1.elim e
  | none, some ⟨1, _⟩, ⟨e⟩ => hσψ.elim e
  | none, none, _ => rfl

end Lines

section Fusion

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [IsFusion ℂ M] {ψ σ : M}

/-- An action of the fermion may be scaled. -/
theorem exists_scaled_action (hσ : Simple σ) (d : ψ ⊗ ψ ≅ 𝟙_ M) (t : σ ⊗ ψ ≅ σ) :
    ∃ t : σ ⊗ ψ ≅ σ, t.hom ▷ ψ ≫ t.hom =
      Complex.I • (α_ σ ψ ψ).hom ≫ σ ◁ d.hom ≫ (ρ_ σ).hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  let m := α_ σ ψ ψ ≪≫ whiskerLeftIso σ d ≪≫ ρ_ σ
  obtain ⟨z, hz⟩ := FSymbol.exists_eq_smul_id_of_simple (k := ℂ) σ (m.inv ≫ t.hom ▷ ψ ≫ t.hom)
  have hz' : t.hom ▷ ψ ≫ t.hom = z • m.hom := by
    rw [← cancel_epi m.inv, hz, Linear.comp_smul, m.inv_hom_id]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    have : IsIso (0 : σ ⟶ σ) := hz ▸ inferInstance
    exact id_nonzero σ ((isIsoZeroSelfEquiv σ).1 this)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.I / z) (n := 2) zero_lt_two
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hw
    exact hw.elim Complex.I_ne_zero hz0
  refine ⟨⟨w • t.hom, w⁻¹ • t.inv, ?_, ?_⟩, ?_⟩
  · simp [smul_smul, hw0]
  · simp [smul_smul, hw0]
  · calc
      _ = (w ^ 2) • (t.hom ▷ ψ ≫ t.hom) := by
        simp [smul_smul, sq]
      _ = _ := by
        rw [hz', hw, smul_smul, div_mul_cancel₀ _ hz0]
        rfl

variable [BraidedCategory M]

theorem LineAction.nonempty_lineCrossing {F : FermionLines M} (A : LineAction F σ)
    (hσ : F.HasCharge 1 σ) (hS : ∀ i, Simple (F.withObject σ i))
    (hi : ∀ i j, Nonempty (F.withObject σ i ≅ F.withObject σ j) → i = j)
    (hs : ∀ X, Simple X → ∃ i, Nonempty (X ≅ F.withObject σ i))
    (h1 : ∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ A.onSquare = f) : Nonempty (LineCrossing F) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  obtain ⟨B⟩ := A.nonempty_lineAbsorption (FSymbol.homOrthogonal_of_simple (k := ℂ) _ hS hi)
    (fun i f => have := hS i; FSymbol.exists_eq_smul_id_of_simple _ f)
    (FSymbol.nonempty_decomposition_of_simple (k := ℂ) _ hs) hσ
    (fun i => have := hS i; Simple.not_isZero _) h1
  exact ⟨B.lineCrossing⟩

/-- There are crossings when the maps from the unit to the square of the object are invariant. -/
theorem exists_lineCrossing_of_invariant (h1 : Simple (𝟙_ M)) (hψ : Simple ψ)
    (hσ : Simple σ) (hψ1 : IsEmpty (ψ ≅ 𝟙_ M)) (hσ1 : IsEmpty (σ ≅ 𝟙_ M)) (hσψ : IsEmpty (σ ≅ ψ))
    (hall : ∀ Y : M, Simple Y → Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ψ) ∨ Nonempty (Y ≅ σ))
    (d : ψ ⊗ ψ ≅ 𝟙_ M) (hβ : (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ))
    (hβ' : (β_ σ ψ).hom ≫ (β_ ψ σ).hom = (-1 : ℂ) • 𝟙 (σ ⊗ ψ)) (t : σ ⊗ ψ ≅ σ)
    (ht : t.hom ▷ ψ ≫ t.hom = Complex.I • (α_ σ ψ ψ).hom ≫ σ ◁ d.hom ≫ (ρ_ σ).hom)
    (hf : ∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ actTwice d (actSecond σ t.hom) (actFirst t.hom σ) = f) :
    ∃ F : FermionLines M, Nonempty (LineCrossing F) ∧ F.HasCharge 1 σ ∧
      ∀ X : M, Simple X → (∃ a, Nonempty (X ≅ F.line a)) ∨ Nonempty (X ≅ σ) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have hF := FermionLines.ofFermion_square d hβ
  have hσF : (FermionLines.ofFermion d hβ).HasCharge 1 σ := by
    rw [FermionLines.HasCharge, sign_one]
    exact hβ'
  have hs (X : M) (hX : Simple X) :
      ∃ i, Nonempty (X ≅ (FermionLines.ofFermion d hβ).withObject σ i) := by
    obtain h | h | h := hall X hX
    · exact ⟨some 0, h⟩
    · exact ⟨some 1, h⟩
    · exact ⟨none, h⟩
  refine ⟨_, LineAction.nonempty_lineCrossing (.ofIso (F := .ofFermion d hβ) t ?_) hσF
    (simple_ofFermion h1 hψ hσ) (eq_of_nonempty_iso hψ1 hσ1 hσψ) hs ?_, hσF, fun X hX => ?_⟩
  · rw [hF]
    exact ht
  · intro f
    change f ≫ actTwice (FermionLines.ofFermion d hβ).square (actSecond σ t.hom)
      (actFirst t.hom σ) = f
    rw [hF]
    exact hf f
  · obtain h | h | h := hall X hX
    · exact .inl ⟨0, h⟩
    · exact .inl ⟨1, h⟩
    · exact .inr h

end Fusion

end FurtherProofs.EmergentFermions
