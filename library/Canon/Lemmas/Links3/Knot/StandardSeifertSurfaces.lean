import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Surface.PlanarType

/-!
# Two oriented Seifert surfaces

* The flat disc with the upward normal is an oriented Seifert surface of the round unknot.
* The band with one full twist is an oriented Seifert surface of the Hopf link of its two edges.
-/

namespace Published3.StandardSeifertSurfaces

open Knot

/-- The flat disc with the upward normal is an oriented Seifert surface of the round unknot. -/
theorem isOrientedSurface_planeDisc :
    IsSeifertMatrix.IsOrientedSurface unknot planeDisc fun _ => EuclideanSpace.single 2 1 := by
  refine ⟨⟨0, planeDisc_isOfType⟩, fun p hp => ?_, fun p hp => ?_, contDiff_const,
    fun p _ => by simp, fun γ w hγ hw => ?_⟩
  · rw [carrier_unknot] at hp
    exact isSurfaceAt_planeDisc hp
  · rw [carrier_unknot] at hp ⊢
    exact isSurfaceWithEdgeAt_planeDisc hp
  · obtain ⟨h1, h2⟩ := planeDisc_velocity hγ hw 1
    refine ⟨h1, fun i t h0 => ?_⟩
    obtain ⟨d, hd, hdet⟩ := h2 i t h0
    rw [hdet, one_mul]
    exact hd

/-- The band with one full twist is an oriented Seifert surface of the link of its two edges. -/
theorem isOrientedSurface_twistedBand :
    IsSeifertMatrix.IsOrientedSurface bandLink twistedBand bandNormal := by
  refine ⟨⟨0, Surface.isOfType_cylinder.of_homeomorph bandHomeomorph.symm⟩,
    fun p hp => ?_, fun p hp => ?_, contDiff_bandNormal, fun p hp => norm_bandNormal hp,
    fun γ w hγ hw => twistedBand_velocity hγ hw⟩
  · rw [carrier_bandLink] at hp
    exact isSurfaceAt_twistedBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
  · rw [carrier_bandLink] at hp ⊢
    exact isSurfaceWithEdgeAt_twistedBand hp.1 hp.2

end Published3.StandardSeifertSurfaces
