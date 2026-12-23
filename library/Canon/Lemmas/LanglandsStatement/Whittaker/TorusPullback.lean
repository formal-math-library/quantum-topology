import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.NerveTrivialFibration

/-!
# Crystals on a prestack equivalent to the point

If the projection of a prestack in groupoids to algebras is an equivalence that is surjective on
objects, its de Rham prestack has contractible spaces of points, and pullback from the point is an
equivalence of quasi-coherent sheaves.

## Main results

* `DerivedGeometry.ClassicalPrestack.trivialFibrations_deRham_proj`.
* `DerivedGeometry.Prestack.isEquivalence_underlyingPullback_toPoint`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The de Rham prestack of a prestack in groupoids equivalent to the point has contractible
spaces of points. -/
theorem ClassicalPrestack.trivialFibrations_deRham_proj (X : ClassicalPrestack k)
    [X.p.IsEquivalence] (hX : Function.Surjective X.p.obj) :
    SSet.trivialFibrations X.deRham.proj :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (isPullback_fibreProduct _ _) (InfinityCat.trivialFibrations_nerveMap X.p hX)

/-- Pullback from the point to a prestack with contractible spaces of points is an equivalence of
quasi-coherent sheaves. -/
theorem Prestack.isEquivalence_underlyingPullback_toPoint [Algebra ℚ k] (Y : Prestack k)
    (hY : SSet.trivialFibrations Y.proj) :
    InfinityCat.IsEquivalence (underlyingPullback (toPoint Y)) := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_moduleFamily (k := k)
  refine isEquivalence_underlying_pullback_of_fibrewise (toPoint Y) fun A => ?_
  let c : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const A
  have hs : HigherCat.IsWeakEquivalence (pullback.snd Y.proj c) :=
    HigherCat.isWeakEquivalence_of_rlp_monomorphisms
      (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
        (IsPullback.of_hasPullback Y.proj c) hY)
  have : IsIso (pullback.snd (point k).proj c) := by
    have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 (animatedAlgebras k)))
    infer_instance
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (pullback.snd (point k).proj c)) ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mpr hs
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

end DerivedGeometry

end
