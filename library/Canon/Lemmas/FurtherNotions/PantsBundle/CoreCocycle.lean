/-
The signature cocycle in the core of the Casson invariant is the signature of surface bundles.
-/
import Canon.Lemmas.Manifold.SignatureUniqueBoundary
import Canon.Lemmas.FurtherNotions.PantsBundle.SignatureCocycle
import Canon.Surface.CoreCocycle

/-!
# The core of the Casson invariant and the signature of surface bundles

The core of the Casson invariant is the rational function whose coboundary is `c - 3τ`, where `c` is
given by the intersection number `k(φ⁻¹) · k(ψ)` and `τ` is minus Meyer's signature of the action on
first homology.  The integer `τ(φ, ψ)` is the signature of every bundle over the pair of pants with
monodromies `φ` and `ψ`, and there is such a bundle.

## Main results

* `FurtherNotions.PantsBundle.coreCocycle_eq_sub_signature`: the signature of every bundle.
* `FurtherNotions.PantsBundle.exists_coreCocycle_eq_sub_signature`: there is a bundle.
-/

open Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type} [TopologicalSpace F]
  [T2Space F] [CompactSpace F] [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {e : S → F} {g : ℕ}
  {b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {b' : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod oF (∅ : Set F)}

/-- **The signature cocycle is the signature of surface bundles**, after Meyer.  Let a disc be glued
to the boundary circle of `S`, and let `f` and `h` represent the extensions of `φ` and `ψ` by the
identity.  Then `τ(φ, ψ)` is the signature `σ` of every bundle over the pair of pants with the
closed surface as fibre and monodromies `f` and `h`. -/
theorem coreCocycle_eq_sub_signature (he : StableMappingClass.IsGluingOn o oF e 0 1)
    (hcap : StableMappingClass.IsExtensionHom o oF e cap)
    (hQ : Manifold.IsHomologyIntersectionForm o Q) (hb : Surface.IsSymplecticBasis o b)
    (hb' : Surface.IsSymplecticBasis oF b')
    (k : groupCohomology.cocycles₁ (Rep.of ((Surface.HomeoMod.homologyAction o).comp
      (Surface.Mod.toHomeoMod o (∅ : Set S))))) {φ ψ : Surface.Mod o (∅ : Set S)}
    {f h : Surface.diffeoGroup oF (∅ : Set F)} (hf : cap φ = QuotientGroup.mk f)
    (hh : cap ψ = QuotientGroup.mk h) {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E]
    [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E]
    {oE : Manifold.Orientation (𝓡∂ 4) E} {p : E → pants}
    (H : IsPantsBundle oF oE p (f : F ≃ₜ F) (h : F ≃ₜ F)) {σ : ℤ}
    (hσ : Manifold.IsSignature 1 oE σ) :
    Surface.coreCocycle o hQ hb k (φ, ψ) = Q (k φ⁻¹) (k ψ) - 3 * σ := by
  rw [hσ.eq_of_halfSpace (isSignature_of_isExtensionHom he hcap hb hb' hf hh H)]
  rfl

/-- Let a disc be glued to the boundary circle of `S`.  For mapping classes `φ` and `ψ` of `S` there
is a bundle over the pair of pants, with the closed surface as fibre, whose monodromies represent
the extensions of `φ` and `ψ` by the identity and whose signature is `τ(φ, ψ)`. -/
theorem exists_coreCocycle_eq_sub_signature (he : StableMappingClass.IsGluingOn o oF e 0 1)
    (hcap : StableMappingClass.IsExtensionHom o oF e cap)
    (hQ : Manifold.IsHomologyIntersectionForm o Q) (hb : Surface.IsSymplecticBasis o b)
    (hb' : Surface.IsSymplecticBasis oF b')
    (k : groupCohomology.cocycles₁ (Rep.of ((Surface.HomeoMod.homologyAction o).comp
      (Surface.Mod.toHomeoMod o (∅ : Set S))))) (φ ψ : Surface.Mod o (∅ : Set S)) :
    ∃ (f h : Surface.diffeoGroup oF (∅ : Set F)) (E : Type) (_ : TopologicalSpace E)
      (_ : CompactSpace E) (_ : T2Space E) (_ : ChartedSpace (EuclideanHalfSpace 4) E)
      (_ : IsManifold (𝓡∂ 4) ∞ E) (oE : Manifold.Orientation (𝓡∂ 4) E) (p : E → pants) (σ : ℤ),
      cap φ = QuotientGroup.mk f ∧ cap ψ = QuotientGroup.mk h ∧
        IsPantsBundle oF oE p (f : F ≃ₜ F) (h : F ≃ₜ F) ∧ Manifold.IsSignature 1 oE σ ∧
        Surface.coreCocycle o hQ hb k (φ, ψ) = Q (k φ⁻¹) (k ψ) - 3 * σ := by
  obtain ⟨f, h, E, _, _, _, _, _, oE, p, hf, hh, H, hσ⟩ := exists_isSignature hb' (cap φ) (cap ψ)
  exact ⟨f, h, E, _, inferInstance, inferInstance, _, inferInstance, oE, p, _, hf.symm, hh.symm, H,
    hσ, coreCocycle_eq_sub_signature he hcap hQ hb hb' k hf.symm hh.symm H hσ⟩

end FurtherNotions.PantsBundle
