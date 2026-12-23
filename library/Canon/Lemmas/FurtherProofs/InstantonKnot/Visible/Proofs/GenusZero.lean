/-
Knots of the three-sphere of genus zero.
-/
import Canon.Lemmas.Bordism.PlanarDisc
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Knot.DiscBordism
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LeastSurface
import Canon.Lemmas.Surface.TypeGenus

/-!
# Knots of genus zero

A disc that a knot bounds is a connected bordism of genus zero, so a standard disc, and along it the
knot shrinks to the unknot.

## Main results

* `InstantonKnot.isotopicB_unknot_of_genus_eq_zero`
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A knot of the three-sphere of genus zero is the unknot.** -/
theorem isotopicB_unknot_of_genus_eq_zero
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : Knot.genus K = 0) :
    K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨k, hk⟩ := Knot.Link.exists_isotopic_toSphere K
  rw [Knot.genus_eq_of_isotopic_sphere hk, Knot.genus_toSphere] at hK
  obtain ⟨F, hF⟩ := Knot.exists_isSeifertSurface k
  obtain ⟨F, hF, hg⟩ := Knot.exists_isSeifertSurface_genus hF
  obtain ⟨ν, h⟩ := exists_isOrientedSpan hF
  obtain ⟨cs, hm, hsd, hi, hb⟩ :=
    Knot.exists_chartedSpace_of_isSurfaceAt h.isSurfaceAt h.isSurfaceWithEdgeAt
  obtain ⟨W, e, he, hei, hek⟩ := h.exists_bordism_of_isSmoothDomain hsd hi hb
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 h.isConnected
  have : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  refine hk.trans (Knot.isotopic_unknot_of_equiv_disc he.contMDiff he.injective hei hek
    (BordismB.equiv_disc_of_genus_eq_zero W fun c => ?_)).toSphere
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ((BordismB.isOfType_carrier W x).of_homeomorph e).genus_unique (hK ▸ hg)

end FurtherProofs.InstantonKnot

end
