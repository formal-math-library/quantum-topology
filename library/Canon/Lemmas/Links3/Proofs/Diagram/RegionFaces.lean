/-
The faces of a diagram in the proofs are its regions with corners.
-/
import Canon.Lemmas.Lescop.BigonFaces
import Canon.Published3.LinkDiagram.Region

/-!
# Faces and regions of a link diagram

The proofs about pushing a strand across another take the faces of a diagram as the classes of darts
that see one face.  These are the official regions of the diagram that have a corner at a crossing,
so all regions if the diagram has no circle without crossings.

## Main definition and results

* `Published3.Links.RegionFaces.toRegion`: the region of a face.
* `Published3.Links.RegionFaces.faceSetoid_iff`: two darts see one face exactly when they have the
  same region.
* `Published3.Links.RegionFaces.toRegion_surjective_iff`: when the faces are all the regions.
-/

open Diagram Lescop Published3.LinkDiagram

namespace Published3.Links.RegionFaces

variable (D : PD)

/-- The region of a face. -/
def toRegion (F : Quotient (faceSetoid D)) : Region D :=
  Sum.inl F

/-- The face that a dart sees is the region of the dart. -/
theorem toRegion_faceOf (d : D.Dart) : toRegion D (faceOf D d) = regionAt D d :=
  rfl

/-- Different faces are different regions. -/
theorem toRegion_injective : Function.Injective (toRegion D) :=
  Sum.inl_injective

variable {D} in
/-- Two darts see one face exactly when they have the same region. -/
theorem faceSetoid_iff (d d' : D.Dart) : faceSetoid D d d' ↔ regionAt D d = regionAt D d' :=
  Quotient.eq.symm.trans (toRegion_injective D).eq_iff.symm

/-- The faces are all the regions exactly when the diagram has no circle without crossings. -/
theorem toRegion_surjective_iff : Function.Surjective (toRegion D) ↔ D.loops = 0 := by
  constructor
  · intro h
    by_contra hD
    obtain ⟨F, hF⟩ := h (Sum.inr (⟨0, Nat.pos_of_ne_zero hD⟩, true))
    exact Sum.inl_ne_inr hF
  · rintro h (F | ⟨i, -⟩)
    · exact ⟨F, rfl⟩
    · exact absurd i.2 (by omega)

end Published3.Links.RegionFaces
