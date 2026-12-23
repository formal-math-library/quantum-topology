/-
Two constructions of the natural isomorphism of functors of skein categories induced by an isotopy.
-/
import Canon.Published2.SkeinCategory.InducedIso

/-!
# The isomorphism induced by an isotopy of embeddings

An isotopy of embeddings of a surface in another one gives an isomorphism between the functors of
skein categories that its ends induce.  `RibbonGraphB.SkeinCat.inducedIsoOfIsotopy` and
`Published2.SkeinCategory.inducedIso` are the same isomorphism.

## Main results

* `Published2.Links.SkeinCategory.inducedIsoOfIsotopy_eq_inducedIso`
-/

open CategoryTheory RibbonGraphB TopologicalSpace
open scoped ContDiff Manifold

universe w v u

namespace Published2.Links.SkeinCategory

open Published2.SkeinCategory

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [T2Space N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens M} {V : Opens N} {σ : ℝ → M → N}

/-- **The isomorphism of the functors induced by the ends of an isotopy**, built from the vertical
ribbons moved level by level, is the isomorphism whose components are the images of the identity
diagrams under the track of the isotopy. -/
theorem inducedIsoOfIsotopy_eq_inducedIso (hσ : IsEmbeddingIsotopy σ U V)
    (hinj₀ : Function.Injective (σ 0)) (hinj₁ : Function.Injective (σ 1))
    (hdet₀ : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 0) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hdet₁ : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ 1) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    SkeinCat.inducedIsoOfIsotopy k θ (C := C) hσ hinj₀ hinj₁ hdet₀ hdet₁ =
      inducedIso k θ σ hσ.contMDiff hσ.mapsTo hσ.injOn hσ.det_pos hinj₀ hinj₁ hdet₀ hdet₁ :=
  Iso.ext (NatTrans.ext (funext fun _ => rfl))

end Published2.Links.SkeinCategory
