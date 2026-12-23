import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Lemmas.Links2.Proofs.KanExtension.LeftExtended
import Canon.Published2.InfinityCat.PointwiseKanExtension

/-!
# Left Kan extensions at one object

In the proofs a map out of an infinity-category is extended at an object from the full part on a
property of the objects if its value there is the colimit of its values on the slice of the part.
This says that the map is officially a left Kan extension of its restriction at this object.

## Main result

* `Published2.Links.KanExtension.isExtendedAt_iff_isLeftKanExtendedAt`
-/

open CategoryTheory MonoidalCategory Limits Simplicial SSet
open CartesianMonoidalCategory (fst snd)
open InfinityCat InfinityCat.KanExtensions InfinityFoundations

universe u

namespace Published2.Links.KanExtension

variable {C D E : SSet.{u}} [Quasicategory E]

/-- The cone on the slice of a map in the proofs is a colimit cone exactly when the official one
is. -/
private theorem isColimitCylinder_commaCone_iff (f : C ⟶ D) (G : D ⟶ E) (d : D _⦋0⦌) :
    SSet.IsColimitCylinder (commaCone f d ≫ G) (G.app _ d) ↔
      IsColimitCocone ((pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1]) ≫
        sliceOverCone d ≫ G) (G.app _ d) := by
  have hP : IsPullback (pullback.fst f (Export.sliceOverVertexForget d))
      (pullback.snd f _ ≫ (Export.SliceOverVertexBridge.iso d).hom) f (overVertex.forget d) :=
    (IsPullback.of_hasPullback f (Export.sliceOverVertexForget d)).of_iso
      (Iso.refl _) (Iso.refl _) (Export.SliceOverVertexBridge.iso d) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [sliceOverVertexForget_eq])
  let j := (baseChange.isPullback f (overVertex.forget d)).isoIsPullback _ _ hP
  have hj : j.inv ≫ (SSet.baseChange.complex f (overVertex.forget d)).ι ≫ fst _ _ =
      pullback.snd f _ ≫ (Export.SliceOverVertexBridge.iso d).hom :=
    IsPullback.isoIsPullback_inv_snd _ _ (baseChange.isPullback f (overVertex.forget d)) hP
  have e : (pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1]) ≫ sliceOverCone d ≫ G =
      j.inv ▷ Δ[1] ≫ commaCone f d ≫ G := by
    rw [commaCone, sliceOverCone_eq]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, ← hj, comp_whiskerRight_assoc]
  rw [isColimitCocone_iff_isColimitCylinder, e]
  refine ⟨Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _, fun h => ?_⟩
  have h' := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso j.hom h
  rwa [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp] at h'

/-- **Extensions at one object.** A map is extended at the object `x` from the full part on `P`
exactly when it is officially a left Kan extension at `x` of its restriction to this part. -/
theorem isExtendedAt_iff_isLeftKanExtendedAt (P : D _⦋0⦌ → Prop) (G : D ⟶ E) (x : D _⦋0⦌) :
    IsExtendedAt P G x ↔ PointwiseKanExtension.IsLeftKanExtendedAt {v | P v} G x := by
  rw [FullPart.isExtendedAt_iff_commaCone, isColimitCylinder_commaCone_iff,
    FullPart.fullSubcomplex_o_eq]
  rfl

end Published2.Links.KanExtension
