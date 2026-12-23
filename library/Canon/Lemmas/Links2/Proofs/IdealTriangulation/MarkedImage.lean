/-
Images of ideal triangulations of marked surfaces: the construction of the proofs and the official
one.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Iso
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Map
import Canon.Published2.IdealTriangulation.Image
import Canon.Published2.MarkedSurface.ArcImage
import Canon.Surface.IdealTriangulation.Moves

/-!
# The image of an ideal triangulation of a marked surface

An isomorphism of marked surfaces restricts to a homeomorphism of the surfaces without their marked
points.  The image of an ideal triangulation under the isomorphism in the sense of the proofs has
the same sides, edges and faces as the official image under this homeomorphism, so both are
isotopic.  The images of ideal arcs agree point by point.

## Main definitions and results

* `Published2.Links.IdealTriangulation.puncturedHomeomorph`: the homeomorphism;
* `Published2.Links.IdealTriangulation.edgeSet_image_toOfficial`: the edges of the two images;
* `Published2.Links.IdealTriangulation.faceSet_image_toOfficial`: their faces;
* `Published2.Links.IdealTriangulation.isIsotopic_image_toOfficial`: they are isotopic;
* `Published2.Links.IdealTriangulation.arcImage_apply`: the images of an ideal arc.
-/

noncomputable section

open Set
open scoped Manifold

namespace Published2.Links.IdealTriangulation

variable {M N : Canon.MarkedSurface} (φ : M.Iso N) (T : Canon.IdealTriangulation M)

/-- The restriction of an isomorphism of marked surfaces to the points that are not marked. -/
def puncturedHomeomorph : M.punctured ≃ₜ N.punctured :=
  φ.toDiffeomorph.toHomeomorph.subtype fun _ => not_congr φ.apply_mem_marked_iff.symm

/-- The sides of the faces of the two images lie on the same edges. -/
theorem side_image_toOfficial :
    (Published2.IdealTriangulation.image (puncturedHomeomorph φ) (toOfficial T)).side =
      (toOfficial (T.map φ)).side :=
  ((toOfficial T).congr_side _).trans ((toOfficial_side T).trans (toOfficial_side (T.map φ)).symm)

/-- **Edges of images.**  The two images have the same edges. -/
theorem edgeSet_image_toOfficial (i : Fin T.numEdges) :
    (Published2.IdealTriangulation.image (puncturedHomeomorph φ) (toOfficial T)).edgeSet i =
      (toOfficial (T.map φ)).edgeSet i := by
  refine image_injective.2 Subtype.val_injective ?_
  refine Eq.trans ?_ (image_edgeSet_toOfficial (T.map φ) i).symm
  rw [Published2.IdealTriangulation.image, Surface.IdealTriangulation.congr_edgeSet, image_image]
  refine Eq.trans ?_ (Canon.IdealArc.inner_map φ (T.edge i)).symm
  rw [← image_edgeSet_toOfficial T i, image_image]
  rfl

/-- **Faces of images.**  The two images have the same faces. -/
theorem faceSet_image_toOfficial (f : Fin T.numFaces) :
    (Published2.IdealTriangulation.image (puncturedHomeomorph φ) (toOfficial T)).faceSet f =
      (toOfficial (T.map φ)).faceSet f := by
  refine image_injective.2 Subtype.val_injective ?_
  refine Eq.trans ?_ (image_faceSet_toOfficial (T.map φ) f).symm
  have h : (Published2.IdealTriangulation.image (puncturedHomeomorph φ) (toOfficial T)).faceSet f =
      puncturedHomeomorph φ '' (toOfficial T).faceSet f :=
    range_comp (puncturedHomeomorph φ) ((toOfficial T).faceMap f)
  rw [h, image_image]
  show (fun x : M.punctured => φ.toDiffeomorph x) '' _ =
    (φ.toDiffeomorph ∘ T.face f) '' Canon.stdTriangle \ N.marked
  rw [← image_image (g := φ.toDiffeomorph) (f := Subtype.val), image_faceSet_toOfficial,
    image_sdiff (EquivLike.injective φ.toDiffeomorph), φ.image_marked, image_comp]

/-- **Images of triangulations.**  The image of a triangulation in the sense of the proofs is
isotopic to its official image, edge by edge. -/
theorem isIsotopic_image_toOfficial :
    (Published2.IdealTriangulation.image (puncturedHomeomorph φ) (toOfficial T)).IsIsotopic
      (toOfficial (T.map φ)) (Equiv.refl _) :=
  ⟨Homeomorph.refl _, .refl _ (Homeomorph.refl _).isHomeomorph, fun e =>
    (image_id _).trans (edgeSet_image_toOfficial φ T e)⟩

/-- **Images of ideal arcs.**  If a smooth ideal arc in the official sense has the same points as
an ideal arc of the proofs, so have their images under an isomorphism of marked surfaces. -/
theorem arcImage_apply (a : Canon.IdealArc M)
    (γ : {γ : C(unitInterval, M.carrier) //
      Published2.MarkedSurface.IsSmoothIdealArc (𝓡∂ 2) (M.marked : Set M.carrier) γ})
    (h : ∀ t : unitInterval, γ.1 t = a.toFun t) (t : unitInterval) :
    ((MarkedSurface.isoEquiv M N φ).arcImage γ).1 t = (a.map φ).toFun t :=
  congrArg φ.toDiffeomorph (h t)

end Published2.Links.IdealTriangulation
