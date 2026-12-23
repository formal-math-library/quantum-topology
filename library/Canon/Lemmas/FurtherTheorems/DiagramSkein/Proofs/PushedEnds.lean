/-
Links of a marked surface from relative links with ends after the marked points.
-/
import Canon.Lemmas.MixedLemmas.Skein.Proofs.MarkedBasis

/-!
# Links of a marked surface and their level pushes

The level push brings the ends of a link of a marked surface, which lie over the marked points, to
the middle level of `F × [0, 1]`.  For given ends, taking a level push back to its link is a linear
map from the relative skein module to the skein module of the marked surface, and links on the
middle level come from links drawn by their centre lines.

## Main results

* `MixedLemmas.Skein.IsForwardFlow.exists_linearMap_levelPush`: the linear map.
-/

open scoped Manifold ContDiff
open Set _root_.Skein _root_.Skein.RelFibred

namespace MixedLemmas.Skein

/-- **Links and their level pushes.**  Let the level push along a forward flow carry directed ends
over the marked points to the middle level.  Then there is a linear map from the relative skein
module of the latter to the skein module of the marked surface which takes the class of the level
push of a link with these ends to the class of the link, and the class of a link on the middle level
to that of a link drawn by its centre lines. -/
theorem IsForwardFlow.exists_linearMap_levelPush {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {r k : ℕ}
    {o : Manifold.Orientation (𝓡∂ 2) F} {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    {φ : ℝ → F → F} {η : F → ℝ} {ξ : Fin k → ℝ → F × ℝ} {ζ : Fin k → ℝ → F × unitInterval}
    (hφ : IsForwardFlow o B φ) (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) (hκ : IsEndCharts o B κ)
    (hξf : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ) (hξ : ∀ e, IsMarkedEnd B κ (ξ e))
    (hξB : ∀ e, (ξ e 0).1 ∈ B) (hζ : ∀ e t, (ζ e t).2 = unitInterval.half)
    (hξζ : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, levelPush φ η (ξ e t) = ζ e t) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ j : Directed.RelSkeinModule (o.prod (Manifold.Orientation.icc 0 1)) univ ζ R A →ₗ[R]
        MarkedSkeinModule o B R A,
      (∀ L : MarkedLink (𝓡∂ 2) B, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ L.1 →
        j (Directed.RelSkeinModule.mk _ univ ζ R A (levelPush φ η '' L.1)) =
          MarkedSkeinModule.mk o R A L) ∧
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × unitInterval) (a : Fin m → ℝ × ℝ → F × unitInterval)
        (C : Set F), IsRelLinkParam ((𝓡∂ 2).prod (𝓡∂ 1)) univ ζ b a →
        bandSet b ∪ arcSet a ⊆ univ ×ˢ {unitInterval.half} →
        relCoreSet b a = (fun x => (x, unitInterval.half)) '' C →
        ∃ L : MarkedLink (𝓡∂ 2) B, IsFlatlyDrawnBy o L C ∧
          j (Directed.RelSkeinModule.mk _ univ ζ R A (bandSet b ∪ arcSet a)) =
            MarkedSkeinModule.mk o R A L := by
  obtain ⟨e, he⟩ := hφ.exists_linearEquiv_levelPush hη hξf hζ hξζ R A
  obtain ⟨f, hf⟩ := exists_linearMap_linkClass hκ hξ R A
  have key : ∀ L : MarkedLink (𝓡∂ 2) B, Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ L.1 →
      f (e.symm (Directed.RelSkeinModule.mk _ univ ζ R A (levelPush φ η '' L.1))) =
        MarkedSkeinModule.mk o R A L := fun L hL => by
    rw [← he L.1 hL, e.symm_apply_apply, hf L.1 hL, linkClass_eq]
  refine ⟨f ∘ₗ e.symm.toLinearMap, key, fun n m b a C hba hflat hC => ?_⟩
  obtain ⟨g, hg, hgs⟩ := hφ.exists_isRelLinkParam_levelPush hη hξf hζ hξζ hba
  obtain ⟨L, hL, hLC⟩ := hκ.exists_isDrawnBy hφ hη hξ hξB hg
    (fun q hq => push_eq_of_levelPush_eq (hgs q hq)) hflat hC
  refine ⟨L, hLC, ?_⟩
  have h1 := key L ⟨n, m, _, _, hg, by rw [hL, image_union, bandSet_comp, arcSet_map]⟩
  rwa [hL, image_image, image_congr hgs, image_id'] at h1

end MixedLemmas.Skein
