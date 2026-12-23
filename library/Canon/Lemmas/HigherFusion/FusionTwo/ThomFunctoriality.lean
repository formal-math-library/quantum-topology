import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Functoriality of Thom spectra over Stiefel–Borel spaces and of homotopy groups

A composite of maps of spectra induces the composite of the homomorphisms of homotopy groups, and
maps of Thom spectra over composable equivariant maps compose.
-/

open CategoryTheory

namespace HigherFusion

universe u

/-- The homomorphism of homotopy groups of a composite is the composite. -/
theorem homotopyGroupMap_comp {X Y Z : SequentialSpectrum.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) :
    SequentialSpectrum.Hom.homotopyGroupMap (f ≫ g) n =
      (SequentialSpectrum.Hom.homotopyGroupMap g n).comp
        (SequentialSpectrum.Hom.homotopyGroupMap f n) := by
  ext x
  obtain ⟨j, y, rfl⟩ := X.homotopyGroupOf_surjective n x
  simp only [MonoidHom.comp_apply, SequentialSpectrum.Hom.homotopyGroupMap_of]
  congr 1
  induction y using Quotient.inductionOn with
  | _ γ => rfl

/-- The identity map of a spectrum induces the identity of its homotopy groups. -/
theorem homotopyGroupMap_id (X : SequentialSpectrum.{u}) (n : ℤ) :
    SequentialSpectrum.Hom.homotopyGroupMap (𝟙 X) n = MonoidHom.id _ := by
  ext x
  obtain ⟨j, y, rfl⟩ := X.homotopyGroupOf_surjective n x
  simp only [MonoidHom.id_apply, SequentialSpectrum.Hom.homotopyGroupMap_of]
  congr 1
  induction y using Quotient.inductionOn with
  | _ γ => rfl

variable {Γ Γ' Γ'' : Type} [Group Γ] [Group Γ'] [Group Γ''] {m n : ℕ} {P P' P'' : Type}
  [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace P''] [MulAction Γ P]
  [MulAction Γ' P'] [MulAction Γ'' P'']
  {ρ : Γ →* Matrix.orthogonalGroup (Fin m) ℝ} {ρ' : Γ' →* Matrix.orthogonalGroup (Fin m) ℝ}
  {ρ'' : Γ'' →* Matrix.orthogonalGroup (Fin m) ℝ}

/-- The map of Thom spectra over a composite is the composite of the maps. -/
theorem spectrumMap_comp {φ : Γ →* Γ'} (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) {ψ : Γ' →* Γ''}
    (hρ' : ∀ γ, ρ'' (ψ γ) = ρ' γ) {g : P' → P''} (hg : ∀ γ p, g (γ • p) = ψ γ • g p)
    (hgc : Continuous g) {χ : Γ →* Γ''} (hρ'' : ∀ γ, ρ'' (χ γ) = ρ γ) {h : P → P''}
    (hh : ∀ γ p, h (γ • p) = χ γ • h p) (hhc : Continuous h) (e : ∀ p, g (f p) = h p) (c : Bool) :
    StiefelThom.spectrumMap (n := n) hρ hf hfc c ≫
      StiefelThom.spectrumMap (n := n) hρ' hg hgc c =
      StiefelThom.spectrumMap (n := n) hρ'' hh hhc c := by
  refine SequentialSpectrum.hom_ext fun q x => ?_
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (StiefelThom.Space.mk ρ'') (Subtype.ext (Prod.ext (e x.1.1) rfl))
    · rfl

/-- The map of Thom spectra over the identity is the identity. -/
theorem spectrumMap_id {φ : Γ →* Γ} (hρ : ∀ γ, ρ (φ γ) = ρ γ) {f : P → P}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) (e : ∀ p, f p = p) (c : Bool) :
    StiefelThom.spectrumMap (n := n) hρ hf hfc c = 𝟙 (StiefelThom.spectrum ρ P c n) := by
  refine SequentialSpectrum.hom_ext fun q x => ?_
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (StiefelThom.Space.mk ρ) (Subtype.ext (Prod.ext (e x.1.1) rfl))
    · rfl

end HigherFusion
