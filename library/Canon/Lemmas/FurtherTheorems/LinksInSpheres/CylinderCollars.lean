/-
Product surfaces in the collars of a cylinder.
-/
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ProductFraming

/-!
# Product surfaces in the collars of a cylinder

The product of the segment and a link is a product in both collars of the cylinder over a closed
3-manifold, and so is its product framing.

## Main results

* `FurtherTheorems.LinksInSpheres.IsProductSurface.isProductInCollar_in`: the incoming collar.
* `FurtherTheorems.LinksInSpheres.IsProductSurface.isProductInCollar_out`: the outgoing collar.
* `FurtherTheorems.LinksInSpheres.isFramedInCollar_in`, `isFramedInCollar_out`: the framings.
-/

open scoped Manifold ContDiff
open Manifold FoamCat Lasagna BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {M : ClosedOrientedManifold 3} {K : OrientedFramedLink (𝓡 3) M.carrier}
  {P : OrientedSurface (𝓡∂ (3 + 1)) (cylinder M).carrier}

/-- The cylinder over a link is a product in the incoming collar. -/
theorem IsProductSurface.isProductInCollar_in (h : IsProductSurface (cylinderDiffeomorph M) K P) :
    IsProductInCollar K (cylinder M).inCollar 1 P :=
  isProductInCollar_of_height (cylinderDiffeomorph M) h
    ((cylinder M).isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
    (fun _ => rfl) (fun p => cylinderInCollar_fst p) fun t ht =>
      ⟨hasDerivAt_collarProfile (by linarith), by positivity⟩

/-- The cylinder over a link is a product in the outgoing collar. -/
theorem IsProductSurface.isProductInCollar_out (h : IsProductSurface (cylinderDiffeomorph M) K P) :
    IsProductInCollar K (cylinder M).outCollar (-1) P :=
  isProductInCollar_of_height (cylinderDiffeomorph M) h
    ((cylinder M).isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
    (fun _ => rfl) (κ := fun t => 1 - collarProfile t) (fun p => cylinderOutCollar_fst p)
    fun t ht => ⟨(hasDerivAt_collarProfile (by linarith)).const_sub 1, by
      rw [neg_mul_neg]; positivity⟩

/-- The product framing is a product in the incoming collar. -/
theorem isFramedInCollar_in :
    IsFramedInCollar K (cylinder M).inCollar (productFraming (cylinderDiffeomorph M) K) :=
  isFramedInCollar_of_height K
    ((cylinder M).isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
    (fun _ => rfl) (fun p => cylinderInCollar_fst p) fun _ ht =>
      hasDerivAt_collarProfile (by linarith)

/-- The product framing is a product in the outgoing collar. -/
theorem isFramedInCollar_out :
    IsFramedInCollar K (cylinder M).outCollar (productFraming (cylinderDiffeomorph M) K) :=
  isFramedInCollar_of_height K
    ((cylinder M).isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (n := ∞) (by simp))
    (fun _ => rfl) (κ := fun t => 1 - collarProfile t) (fun p => cylinderOutCollar_fst p)
    fun _ ht => (hasDerivAt_collarProfile (by linarith)).const_sub 1

end FurtherTheorems.LinksInSpheres

end
