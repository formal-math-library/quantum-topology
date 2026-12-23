/-
The signature cocycle of a surface with one boundary circle, as a signature of surface bundles.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Capping
import Canon.Lemmas.FurtherNotions.PantsBundle.Exists
import Canon.Lemmas.FurtherNotions.PantsBundle.Formula

/-!
# The signature cocycle

Let `F` be a closed surface, obtained from a surface `S` by gluing a disc to its boundary circle.
Two mapping classes of `S` extend by the identity to mapping classes of `F`.  A bundle over the pair
of pants with fibre `F` and these monodromies exists, and its signature is minus Meyer's signature
of the two mapping classes of `S` on first homology.

## Main results

* `FurtherNotions.PantsBundle.exists_isSignature`: two mapping classes of a closed surface.
* `FurtherNotions.PantsBundle.isSignature_of_isExtensionHom`: two mapping classes of a surface with one
  boundary circle.
-/

open Set Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  {b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}

/-- **A bundle for two mapping classes of a closed surface**, with the signature that Meyer's
formula gives. -/
theorem exists_isSignature (hb : Surface.IsSymplecticBasis oF b)
    (φ ψ : Surface.Mod oF (∅ : Set F)) :
    ∃ (f h : Surface.diffeoGroup oF (∅ : Set F)) (E : Type) (_ : TopologicalSpace E)
      (_ : CompactSpace E) (_ : T2Space E) (_ : ChartedSpace (EuclideanHalfSpace 4) E)
      (_ : IsManifold (𝓡∂ 4) ∞ E) (oE : Manifold.Orientation (𝓡∂ 4) E) (p : E → pants),
      QuotientGroup.mk f = φ ∧ QuotientGroup.mk h = ψ ∧
        IsPantsBundle oF oE p (f : F ≃ₜ F) (h : F ≃ₜ F) ∧
        Manifold.IsSignature 1 oE (-Surface.HomeoMod.homologySignature oF b
          (Surface.Mod.toHomeoMod oF ∅ φ, Surface.Mod.toHomeoMod oF ∅ ψ)) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective ψ
  obtain ⟨E, _, _, _, _, _, oE, p, H⟩ := exists_isPantsBundle oF
    ⟨(f : F ≃ₜ F).toEquiv, f.2.1.1.1, f.2.1.1.2.1⟩ ⟨(h : F ≃ₜ F).toEquiv, h.2.1.1.1, h.2.1.1.2.1⟩
    f.2.1.1.2.2 h.2.1.1.2.2
  exact ⟨f, h, E, _, inferInstance, inferInstance, _, inferInstance, oE, p, rfl, rfl, H,
    IsPantsBundle.isSignature (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup ∅) f)
      (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup ∅) h) H hb⟩

variable {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {e : S → F}
  {b' : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E]
  [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E]
  {oE : Manifold.Orientation (𝓡∂ 4) E} {p : E → pants}

/-- **The signature cocycle of a surface with one boundary circle.**  Let a disc be glued to `S`.
The signature of every bundle over the pair of pants with the closed surface as fibre, whose
monodromies represent the extensions of `φ` and `ψ` by the identity, is minus Meyer's signature of
`φ` and `ψ` on the first homology of `S`. -/
theorem isSignature_of_isExtensionHom (hS : StableMappingClass.IsGluingOn o oF e 0 1)
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod oF (∅ : Set F)}
    (hcap : StableMappingClass.IsExtensionHom o oF e cap) (hb' : Surface.IsSymplecticBasis o b')
    (hb : Surface.IsSymplecticBasis oF b) {φ ψ : Surface.Mod o (∅ : Set S)}
    {f h : Surface.diffeoGroup oF (∅ : Set F)} (hf : cap φ = QuotientGroup.mk f)
    (hh : cap ψ = QuotientGroup.mk h)
    (H : IsPantsBundle oF oE p (f : F ≃ₜ F) (h : F ≃ₜ F)) :
    Manifold.IsSignature 1 oE (-Surface.HomeoMod.homologySignature o b'
      (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ)) := by
  rw [homologySignature_eq_of_isExtensionHom hS hcap hb' hb, hf, hh]
  exact IsPantsBundle.isSignature
    (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup ∅) f)
    (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup ∅) h) H hb

end FurtherNotions.PantsBundle
