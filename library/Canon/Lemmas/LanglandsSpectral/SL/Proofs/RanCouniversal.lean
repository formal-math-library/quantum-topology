import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CouniversalBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanEvaluationFibres
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripsRanSpace

/-!
# Couniversal arrows over the Ran space restrict to the powers of the curve

Evaluation over the Ran space has affine fibres and restriction to tuples is its strict base change
along the left fibration `W_{X^I} ⟶ W_Ran`.  So an arrow `ev^* g ⟶ p^* d` through which all arrows
out of values of `ev^*` factor uniquely has the same property on each power of the curve.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isCouniversalOnPowers_of_bijective`: the restriction.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat Simplicial Opposite SSet
open LanglandsStatement
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (W : Prestack k)

omit [IsProper X.hom] in
/-- **Couniversal arrows over the Ran space are couniversal on the powers of the curve.** -/
theorem isCouniversalOnPowers_of_bijective (hL : Prestack.IsPerfectArtinStack (localSystems X W))
    (haff : ∀ (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
      (∃ y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        IsAffineMorphism (Prestack.dgPointsMap (Prestack.pathReplacement.proj
          (fibreToProd (forgetTuple X W (ULift.down I).carrier) u₀
            (restrictToTuple X W (ULift.down I).carrier)))))
    {d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌}
    {g : (Prestack.QCoh (ranSpread X W) : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((Prestack.underlyingPullback (ranEvaluation X W)).app _ g)
      ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W)
        (Prestack.ranSpace X))).app _ d))
    (hθ : ∀ Z, Function.Bijective (pullbackThen (ranEvaluation X W) (edgeHo θ) Z)) :
    IsCouniversalOnPowers X W θ := by
  have := quasicategory_dgAlgebra k
  intro I m hm
  exact bijective_couniversal_of_isPullback (ranEvaluation X W)
    (qcoh_perfect_fibres_of_affine (Prestack.prod.fst _ _) _ hL
      (isAffineMorphism_points_fibreToProd_ranEvaluation X W haff))
    (spreadRangeAt X W I) (leftFibrations_spreadRange X W _)
    (restrictToTuple X W (ULift.down I).carrier) (withTuplesRangeAt X W I)
    (isPullback_restrictToTuple_spreadRange X W _)
    (restrictToTuple_spreadRange X W _) θ hθ m hm

end LanglandsSpectral

end
