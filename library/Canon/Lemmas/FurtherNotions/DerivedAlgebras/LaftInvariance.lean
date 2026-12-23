import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Prestacks equivalent to one locally almost of finite type

An equivalence of prestacks is a weak equivalence on the points of every algebra.  So a prestack
with an equivalence to one that is convergent is convergent, and likewise for the preservation of
filtered colimits of truncated algebras.

## Main results

* `FurtherNotions.DerivedAlgebras.isConvergent_of_isEquivalence`
* `FurtherNotions.DerivedAlgebras.preservesFilteredColimitsOfTruncated_of_isEquivalence`
* `FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_of_isEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable {k : Type u} [CommRing k] {X Y : Prestack k} (f : Y ⟶ X)
  (hf : InfinityCat.IsEquivalence (Hom.points f))

include hf

/-- A prestack equivalent to a convergent one is convergent. -/
theorem isConvergent_of_isEquivalence (hX : X.IsConvergent) : Y.IsConvergent := fun T hT => by
  have hw : ∀ {S : SSet.{u + 1}} (r : S ⟶ (animatedAlgebras k : SSet.{u + 1})),
      HigherCat.IsWeakEquivalence (mapOver.postcomp r (Hom.points f) (Hom.points_proj f)) :=
    fun r => mapOver.isWeakEquivalence_postcomp_of_fibrewise r Y.property X.property _
      (Hom.points_proj f) fun s => isWeakEquivalence_fibre_of_isEquivalence f hf (r.app _ s)
  have : ∀ {S : SSet.{u + 1}} (r : S ⟶ (animatedAlgebras k : SSet.{u + 1})),
      KanComplex (mapOver r Y.proj) := fun r => Y.property.kanComplex_mapOver r
  have : ∀ {S : SSet.{u + 1}} (r : S ⟶ (animatedAlgebras k : SSet.{u + 1})),
      KanComplex (mapOver r X.proj) := fun r => X.property.kanComplex_mapOver r
  have h := (isLocalAlong_iff_isEquivalence_precomp _ _).1 (hX T hT)
  rw [isEquivalence_iff_isWeakEquivalence] at h
  refine (isLocalAlong_iff_isEquivalence_precomp _ _).2
    ((isEquivalence_iff_isWeakEquivalence _).2
      (HigherCat.IsWeakEquivalence.of_comp_right (hw _) ?_))
  rw [← mapOver.postcomp_precomp]
  exact (hw _).comp h

/-- A prestack equivalent to one that preserves filtered colimits of truncated algebras preserves
them. -/
theorem preservesFilteredColimitsOfTruncated_of_isEquivalence {n : ℕ}
    (hX : PreservesFilteredColimitsOfTruncated n X) : PreservesFilteredColimitsOfTruncated n Y := by
  intro J _ _ h x hh
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2
    ((isWeakEquivalence_fst_iff_pointsAtStart Y _ rfl).1 ?_)
  exact Eventual.isWeakEquivalence_start_of_fibrewise Y.property X.property (Hom.points f)
    (Hom.points_proj f) (isWeakEquivalence_fibre_of_isEquivalence f hf)
    (isWeakEquivalence_fst_of_pointsAtStart X _ rfl
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 (hX J h x hh)))

/-- **A prestack equivalent to one locally almost of finite type is locally almost of finite
type.** -/
theorem isLocallyAlmostOfFiniteType_of_isEquivalence (hX : X.IsLocallyAlmostOfFiniteType) :
    Y.IsLocallyAlmostOfFiniteType :=
  ⟨isConvergent_of_isEquivalence f hf hX.1, fun n =>
    preservesFilteredColimitsOfTruncated_of_isEquivalence f hf (hX.2 n)⟩

end FurtherNotions.DerivedAlgebras

end
