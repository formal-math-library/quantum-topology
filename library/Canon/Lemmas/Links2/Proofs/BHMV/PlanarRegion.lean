import Canon.Lemmas.Links2.Proofs.BHMV.StateSpace
import Canon.Lemmas.Links2.Proofs.FramedLink.Operations
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion

/-!
# Vectors of skeins in a thickened planar region

The open standard handlebody of genus `g` is a disc with `g` holes times an interval.  The linear
map `Canon.BHMVPlanar.regionVector` sends a skein of this product to a vector of the state space of
the handlebody.  For a framed link this is the official vector of its image in the handlebody.

## Main results

* `Published2.Links.BHMV.stateSpaceEquiv_regionVector`: the vectors of framed links agree.
* `Published2.Links.BHMV.eq_regionVector`: they determine the linear map.
-/

open Canon Canon.BHMVPlanar
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BHMV

variable {g : ℕ} (R : Type*) [CommRing R] (A : Rˣ)

/-- The image of a framed link of the thickened region in the handlebody is thickened by the same
annuli of space. -/
private theorem exists_thickens_map
    {L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval)}
    {V : Skein.FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval)}
    (hV : FramedLink.Thickens V L) :
    ∃ V' : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      FramedLink.Thickens V' (L.map (contMDiff_thickenedRegionMap g)
        (leftInverse_thickenedRegionInv g).injective
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv) ∧
      Subtype.val '' (V' : Set (standardHandlebodyUnion [g])) =
        (fun p => !₂[p.1.1.1, p.1.1.2, p.2.1]) '' (V : Set (planarRegion g × openUnitInterval)) :=
  ⟨_, hV.map _ _ _ fun _ _ => BoundarylessManifold.isInteriorPoint,
    Set.image_image Subtype.val (thickenedRegionMap g)
      (V : Set (planarRegion g × openUnitInterval))⟩

/-- **Vectors of framed links in a thickened planar region.**  Let the annuli `V` thicken the framed
link `L` of the product of the disc with `g` holes and the open interval, and let `W` be the same
annuli, seen in the standard handlebody of genus `g` in space.  The vector of the skein of `L` is
the official vector of `W`. -/
theorem stateSpaceEquiv_regionVector
    {L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval)}
    {V : Skein.FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval)}
    (hV : FramedLink.Thickens V L)
    {W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies [g])}
    (hW : Subtype.val '' (W : Set (Export.standardHandlebodies [g])) =
      (fun p => !₂[p.1.1.1, p.1.1.2, p.2.1]) '' (V : Set (planarRegion g × openUnitInterval))) :
    stateSpaceEquiv [g] R A (regionVector g R A (SkeinModule.mk _ R A L)) =
      Export.StandardStateSpace.ofLink R A W := by
  obtain ⟨V', hV', hVV'⟩ := exists_thickens_map hV
  refine Eq.trans (congrArg (stateSpaceEquiv [g] R A) ?_)
    (stateSpaceEquiv_vector R A hV' (hW.trans hVV'.symm))
  rw [regionVector, LinearMap.comp_apply, SkeinModule.map_mk]
  rfl

/-- No other linear map sends every framed link of the thickened region to the official vector of
its image in the handlebody. -/
theorem eq_regionVector
    {T : SkeinModule (Skein.thickeningOrientation
        (Skein.Torus.planeManifoldOrientation.restrict (planarRegion g))) R A →ₗ[R]
      bhmvStateSpace R A [g]}
    (hT : ∀ (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval))
      (V : Skein.FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval)),
      FramedLink.Thickens V L →
      ∀ W : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies [g]),
        Subtype.val '' (W : Set (Export.standardHandlebodies [g])) =
          (fun p => !₂[p.1.1.1, p.1.1.2, p.2.1]) '' (V : Set (planarRegion g × openUnitInterval)) →
        stateSpaceEquiv [g] R A (T (SkeinModule.mk _ R A L)) =
          Export.StandardStateSpace.ofLink R A W) :
    T = regionVector g R A := by
  refine SkeinModule.hom_ext fun L => (stateSpaceEquiv [g] R A).injective ?_
  obtain ⟨V, hV⟩ := FramedLink.exists_thickens L
  obtain ⟨V', -, hV'⟩ := exists_thickens_map hV
  obtain ⟨W, hW⟩ := Export.exists_link_standardHandlebodies V'
  exact (hT L V hV W (hW.trans hV')).trans
    (stateSpaceEquiv_regionVector R A hV (hW.trans hV')).symm

end Published2.Links.BHMV

end
