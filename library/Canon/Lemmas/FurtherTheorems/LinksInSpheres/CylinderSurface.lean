/-
The cylinder over a link in a 3-sphere.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.CylinderCollars
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.NearEnd

/-!
# Cylinders over links in 3-spheres

In the product of the segment and a 3-sphere there is exactly one surface that is the product of the
segment and a given link, with its orientation, and it is a product near both ends.

## Main results

* `FurtherTheorems.LinksInSpheres.existsUnique_cylinderSurface`: this surface.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric Manifold FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- There is exactly one surface that is the product of the segment and the link of `X`. -/
theorem existsUnique_cylinderSurface (X : LinkInSphere) :
    ∃! P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder X.sphere).carrier,
      IsProductSurface (cylinderDiffeomorph X.sphere) X.link P := by
  obtain ⟨ν⟩ := X.isSphere'
  obtain ⟨P, hP⟩ := exists_productSurface (cylinderDiffeomorph X.sphere) ν X.link
  refine ⟨P, hP, fun Q hQ => ?_⟩
  have hc : Q.carrier = P.carrier := ext fun w => (hQ.1 w).trans (hP.1 w).symm
  refine OrientedSurface.ext hc (by rw [hQ.2.1, hP.2.1, hc]) (frames_eq hc fun w hw => ?_)
  obtain ⟨⟨x, ξ⟩, hv, hx⟩ := (hQ.1 w).1 hw
  obtain rfl : x = foot (cylinderDiffeomorph X.sphere) w := hx
  obtain ⟨u, hu, hu'⟩ := exists_tangent (cylinderDiffeomorph X.sphere) ν w 1 0
  obtain ⟨v, hv₀, hv'⟩ := exists_tangent (cylinderDiffeomorph X.sphere) ν w 0 ξ
  exact ⟨u, v, hQ.2.2 w u v hu' (hu ▸ one_pos) hv₀ (hv' ▸ hv),
    hP.2.2 w u v hu' (hu ▸ one_pos) hv₀ (hv' ▸ hv)⟩

variable {M : ClosedOrientedManifold 3} {K : OrientedFramedLink (𝓡 3) M.carrier}
  {P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder M).carrier}

/-- The cylinder over a link is a product near the incoming end. -/
theorem IsProductSurface.incoming (h : IsProductSurface (cylinderDiffeomorph M) K P) :
    IsProductNearEnd K (cylinder M).inCollar 1 P :=
  h.isProductInCollar_in.isProductNearEnd

/-- The cylinder over a link is a product near the outgoing end. -/
theorem IsProductSurface.outgoing (h : IsProductSurface (cylinderDiffeomorph M) K P) :
    IsProductNearEnd K (cylinder M).outCollar (-1) P :=
  h.isProductInCollar_out.isProductNearEnd

end FurtherTheorems.LinksInSpheres

end
