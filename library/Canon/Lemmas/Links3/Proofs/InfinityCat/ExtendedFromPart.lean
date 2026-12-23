import Canon.Bridge.Proofs.InfinityCat.Presheaves.DensityExtension
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Extension
import Canon.Lemmas.Links3.Proofs.Quasicategory.PointwiseExtension

/-!
# Left Kan extensions from a full part over pointed finite sets

Let `F` be a map over pointed finite sets, such as a symmetric monoidal functor, and `P` a property
of objects.  `FurtherTheory.GluedHomology.IsExtendedFrom` asks, at each object over `⟨1⟩`, that the
value of `F` be the colimit of its values on the objects with the property.  So it is the official
pointwise left Kan extension `InfinityFoundations.IsPointwiseLeftKanExtension`, for the functor
that `F` gives between the underlying infinity-categories and its restriction to the objects with
the property.

## Main results

* `Published3.Links.ExtendedFromPart.isExtendedFrom_iff`: the two notions agree.
-/

open CategoryTheory MonoidalCategory Simplicial Limits SSet
open CartesianMonoidalCategory (fst)
open FurtherTheory.GluedHomology (IsExtendedFrom)
open InfinityCat (NFin underlying underlyingMap)
open InfinityFoundations (sliceOverCone IsPointwiseLeftKanExtension)

universe u

noncomputable section

namespace Published3.Links.ExtendedFromPart

/-- The image of the tautological cone over `x` on a simplicial subset is a colimit cocone exactly
when that of the collapsing cylinder on the slice of the simplicial subset is one. -/
theorem isColimitCocone_slice_iff {W E : SSet.{u}} [Quasicategory E] (D : W.Subcomplex)
    (x : W _⦋0⦌) (G : W ⟶ E) (z : E _⦋0⦌) :
    InfinityCat.IsColimitCocone (pullback.snd D.ι (Export.sliceOverVertexForget x) ▷ Δ[1] ≫
        sliceOverCone x ≫ G) z ↔
      IsColimitCylinder ((D.preimage (overVertex.forget x)).ι ▷ Δ[1] ≫
        InfinityCat.altSliceOver.slimCocone x ≫ G) z := by
  let i := Export.SliceOverVertexBridge.iso x
  have hp : IsPullback (D.fromPreimage (overVertex.forget x))
      ((D.preimage (overVertex.forget x)).ι ≫ i.inv) D.ι (Export.sliceOverVertexForget x) :=
    (InfinityCat.LeftLocalization.isPullback_fromPreimage (overVertex.forget x) D).flip.of_iso
      (Iso.refl _) (Iso.refl _) i.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [i, InfinityCat.sliceOverVertexForget_eq])
  have he : hp.isoPullback.hom ▷ Δ[1] ≫ pullback.snd D.ι (Export.sliceOverVertexForget x) ▷ Δ[1] ≫
      sliceOverCone x ≫ G = (D.preimage (overVertex.forget x)).ι ▷ Δ[1] ≫
        InfinityCat.altSliceOver.slimCocone x ≫ G := by
    rw [← comp_whiskerRight_assoc, hp.isoPullback_hom_snd,
      InfinityCat.KanExtensions.sliceOverCone_eq, Category.assoc, ← comp_whiskerRight_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, InfinityCat.slimCocone_eq_toConst]
  rw [InfinityCat.isColimitCocone_iff_isColimitCylinder, ← he]
  exact (Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff hp.isoPullback.hom).symm

variable {X V : SSet.{u + 1}} (π : X ⟶ NFin.{u + 1}) (q : V ⟶ NFin.{u + 1})
  [Quasicategory (underlying π : SSet.{u + 1})] [Quasicategory (underlying q : SSet.{u + 1})]

/-- **Left Kan extensions from a full part.** Let `π` and `q` present symmetric monoidal
infinity-categories.  A map `F` over pointed finite sets is extended from the objects with the
property `P` exactly when the functor that it gives between the underlying infinity-categories is
the pointwise left Kan extension of its restriction to the objects with that property. -/
theorem isExtendedFrom_iff (P : X _⦋0⦌ → Prop) (F : X ⟶ V) (hF : F ≫ q = π) :
    IsExtendedFrom π q P F ↔ IsPointwiseLeftKanExtension
      ((underlying π : SSet.{u + 1}).fullSubcomplex_o fun x ↦ P x.1).ι
      (((underlying π : SSet.{u + 1}).fullSubcomplex_o fun x ↦ P x.1).ι ≫ underlyingMap F hF)
      (underlyingMap F hF)
      (fst _ _ ≫ ((underlying π : SSet.{u + 1}).fullSubcomplex_o fun x ↦ P x.1).ι ≫
        underlyingMap F hF) := by
  have hD : (X.fullSubcomplex_o P).preimage (underlying π).ι =
      (underlying π : SSet.{u + 1}).fullSubcomplex_o fun x ↦ P x.1 :=
    preimage_fullSubcomplex (underlying π).ι P
  have : Quasicategory ((X.fullSubcomplex_o P).preimage (underlying π).ι : SSet.{u + 1}) := by
    rw [hD]
    exact quasicategory_fullSubcomplex _
  rw [PointwiseExtension.isPointwiseLeftKanExtension_restrict_iff, ← hD]
  refine (and_iff_right hF).trans (forall_congr' fun x ↦ ?_)
  exact (HomologyTheories.isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone _ F hF x).trans
    (isColimitCocone_slice_iff _ x _ _).symm

end Published3.Links.ExtendedFromPart

end
