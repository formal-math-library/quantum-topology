import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.MarkedFamiliesLocal

/-!
# CoCartesian sections descend along left anodyne monomorphisms

Restriction along a left anodyne map of maps into a left fibration is a trivial fibration, and the
marked families of a coCartesian fibration form left fibrations.  So coCartesian sections descend
along left anodyne monomorphisms.

## Main results

* `InfinityCat.MarkedPair.descends_of_leftAnodyne`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.MarkedPair

/-- CoCartesian sections descend along a left anodyne monomorphism. -/
theorem descends_of_leftAnodyne {X S C K : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : IsCoCartesianFibration q) {r : C ⟶ K} [Mono r] (hr : leftAnodyne r) (v : K ⟶ S) :
    Descends q v r := by
  rw [descends_iff_extends hq, extends_iff_isStablyExtendable]
  have hrange : leftAnodyne (Subcomplex.range r).ι := by
    refine (MorphismProperty.arrow_mk_iso_iff _ ?_).1 hr
    exact Arrow.isoMk (asIso (Subcomplex.toRange r)) (Iso.refl _)
      (by simp)
  have h := isStablyExtendable_of_restricts (χ := v) (c := 𝟙 K) (K := Subcomplex.range r) hq
    fun T => LeftLocalization.restricts_of_leftAnodyne (S := K) _ hrange
      (leftFibrations_markedFamiliesProj hq v T)
  rwa [Category.id_comp] at h

end InfinityCat.MarkedPair
