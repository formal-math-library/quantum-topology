/-
Systems of orientations that a biholomorphism of surfaces matches.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CarriedOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.PulledSystem

/-!
# Matched systems of orientations

Let a biholomorphism of two surfaces carry the tori of the one symmetric product to those of the
other.  Then a system of orientations orients alike what a map to the first symmetric product
carries exactly when its image orients alike what the composite with the biholomorphism carries.

## Main definitions and results

* `FurtherProofs.ContactClass.IsMatchedWith`: systems that orient alike what maps carry to them.
* `FurtherProofs.ContactClass.isMatchedWith_of_isImageSystem`: a system and its image.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.Transport (symMap)
open Supplements.ContactIndependence (OrientsImages)

noncomputable section

namespace FurtherProofs.ContactClass

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
  {Tα Tβ : Set (SymmetricProductSpace S d)} {Tα' Tβ' : Set (SymmetricProductSpace S' d')}

/-- The systems `o` and `o'` on the symmetric products of two surfaces *are matched* by the map `h`
of the surfaces: `o` orients the images under a map to the first symmetric product as another system
orients what is carried exactly when `o'` does so for its composite with `h`, at the complex
structures. -/
def IsMatchedWith (h : S → S') (o : CoherentOrientation 𝒥 Tα Tβ)
    (o' : CoherentOrientation 𝒥' Tα' Tβ') : Prop :=
  ∀ (n : ℕ) (Z : Type) [TopologicalSpace Z] [ChartedSpace (Fin n → ℂ) Z]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Z] (𝒵 : Set (EndomorphismPath 𝓘(ℝ, Fin n → ℂ) Z))
    (Zα Zβ : Set Z) (q : CoherentOrientation 𝒵 Zα Zβ)
    (F : Z → SymmetricProductSpace S d) (F' : Z → SymmetricProductSpace S' d')
    (L : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) Z), (∀ x, Carries h (F x) (F' x)) →
      (OrientsImages F L (complexStructurePath _) q o ↔
        OrientsImages F' L (complexStructurePath _) q o')

/-- A biholomorphism intertwines the complex structures. -/
theorem intertwines_complexStructurePath {Y Y' : Type*} [TopologicalSpace Y]
    [ChartedSpace (Fin d → ℂ) Y] [TopologicalSpace Y'] [ChartedSpace (Fin d → ℂ) Y']
    (Ψ : Y ≃ₘ^ω⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ Y') :
    Intertwines (realDiffeomorph Ψ) (complexStructurePath Y) (complexStructurePath Y') :=
  fun _ y v => mfderiv_real_smul_I (Ψ.contMDiff.mdifferentiable (by simp) y) v

/-- A biholomorphism carries the complex structure to the complex structure. -/
theorem pullbackPath_realDiffeomorph_symm
    (Ψ : SymmetricProductSpace S d ≃ₘ^ω⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d) :
    pullbackPath (realDiffeomorph Ψ).symm (complexStructurePath _) = complexStructurePath _ := by
  refine funext fun s => funext fun y => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := (realDiffeomorph Ψ).surjective y
  obtain ⟨w, rfl⟩ := mfderiv_surjective (realDiffeomorph Ψ) x v
  exact ((intertwines_pullbackPath (realDiffeomorph Ψ).symm _).symm s x w).symm.trans
    (intertwines_complexStructurePath Ψ s x w)

variable {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'}
  {𝒦 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))}
  {Sα Sβ : Set (SymmetricProductSpace S' d)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {p : CoherentOrientation 𝒦 Sα Sβ}

/-- **A system and its image** under a biholomorphism are matched. -/
theorem isMatchedWith_of_isImageSystem (hα : realDiffeomorph (symMap σ) '' Tα = Sα)
    (hβ : realDiffeomorph (symMap σ) '' Tβ = Sβ)
    (h : IsImageSystem (realDiffeomorph (symMap σ)) (complexStructurePath _)
      (complexStructurePath _) o p) : IsMatchedWith σ o p := by
  intro n Z _ _ _ 𝒵 Zα Zβ q F F' L hF
  have hΨ := intertwines_complexStructurePath (symMap (d := d) σ)
  obtain rfl : F' = realDiffeomorph (symMap σ) ∘ F := funext fun x => by
    obtain ⟨r, hr⟩ := SymmetricProductSpace.mk_surjective (F x)
    refine (hF x).unique ⟨r, Equiv.refl _, hr, ?_⟩
    show _ = symMap σ (F x)
    rw [← hr, Transport.symMap_mk]
    rfl
  refine ⟨fun hc => orientsImages_comp hc hα hβ hΨ h, fun hc => ?_⟩
  have h1 := orientsImages_comp (Ψ := (realDiffeomorph (symMap σ)).symm) hc
    (FarFloer.Sutured.image_symm_eq hα) (FarFloer.Sutured.image_symm_eq hβ) hΨ.symm (h.symm hΨ)
  rwa [← Function.comp_assoc, show (realDiffeomorph (symMap σ)).symm ∘
    realDiffeomorph (symMap (d := d) σ) = id from
      funext fun x => (realDiffeomorph (symMap σ)).symm_apply_apply x, Function.id_comp] at h1

end FurtherProofs.ContactClass

end
