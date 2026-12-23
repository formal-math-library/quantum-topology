/-
The value of the link of a framed link does not see a twist of the field.
-/
import Canon.Lemmas.Homfly.PlaneValue.Basic
import Canon.Lemmas.Homfly.Writhe.EquivalentLink
import Canon.Lemmas.Homfly.Writhe.Twist

/-!
# The twist relation for the value of links

Two framed links that show twisted straight strands in a coordinate cube and agree outside run
through the same points in the same directions, so their links are equivalent.

## Main results

* `Homfly.linkValue_eq_of_twistedStrand`: their values agree.
-/

noncomputable section

namespace Homfly

open Set Skein Writhe
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ}

/-- Framed links showing twisted straight strands in the standard cube, equal outside, have
equivalent links. -/
theorem exists_equivalent_link_of_twistedStrand {T T' : FramedCurves}
    (hT : IsSurfaceTangle F ∅ ∅ T) (hT' : IsSurfaceTangle F ∅ ∅ T') {k k' : ℤ}
    (h : ShowsPicture id (twistedStrand k) T) (h' : ShowsPicture id (twistedStrand k') T')
    (ha : AgreeOff id T T') :
    ∃ hn : T.2.1 = T'.2.1, (hn ▸ hT.link).Equivalent hT'.link := by
  refine hT.isFramed.exists_equivalent_link hT'.isFramed
    (exists_dir_of_showsPicture_twistedStrand hT hT' h h' ha) fun j s => ?_
  obtain ⟨i, t, e, -⟩ := exists_dir_of_showsPicture_twistedStrand hT' hT h' h ha.symm j s
  exact ⟨i, t, e⟩

variable {R : Type*} [CommRing R] (v : Rˣ) {z : R} (hz : IsUnit z)

/-- **Twists do not change the value of the link.** Framed links showing twisted straight strands
in an oriented coordinate cube, equal outside, have links of equal value. -/
theorem linkValue_eq_of_twistedStrand {φ : R3 → R3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {T T' : ClosedLink F} {k k' : ℤ}
    (h : ShowsPicture φ (twistedStrand k) T) (h' : ShowsPicture φ (twistedStrand k') T')
    (ha : AgreeOff φ T T') : linkValue v hz T.2.link = linkValue v hz T'.2.link := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  obtain ⟨hn, hequiv⟩ := exists_equivalent_link_of_twistedStrand
    (isSurfaceTangle_mapCurves T.2 hJ) (isSurfaceTangle_mapCurves T'.2 hJ)
    (showsPicture_mapCurves hJ he T.2 hd h) (showsPicture_mapCurves hJ he T'.2 hd h')
    (agreeOff_mapCurves hJ he T.2 T'.2 ha)
  rw [linkValue_eq_of_equivalent v hz rfl (equivalent_link_mapCurves T.2 hJ),
    linkValue_eq_of_equivalent v hz rfl (equivalent_link_mapCurves T'.2 hJ)]
  exact linkValue_eq_of_equivalent v hz hn hequiv

end Homfly
