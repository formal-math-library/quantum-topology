import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.Lemmas.LanglandsTheory.Tori.TwistEquivalence

/-!
# The laws of twisting by local systems

Twisting by a local system that acts as nothing is the identity, and twisting by one local system
and then by another is twisting by a third when acting by the first and then by the second is
acting by the third.  So for an action of a group the twists compose as the local systems multiply.

## Main results

* `LanglandsTheory.representationTwist_eq_id`
* `LanglandsTheory.representationTwist_comp`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial DerivedGeometry InfinityCat
  LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ τ' τ'' : schemeDeRham X ⟶ V)

/-- A local system that acts as nothing twists nothing. -/
theorem representationTwist_eq_id (h : actAt m τ = pullback.fst _ _) :
    representationTwist X m τ = 𝟙 _ := by
  refine (congrArg mappingFibration.postcompAt (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))).trans
    postcompAt_fst
  · refine (twistAt_left m τ).trans ?_
    rw [h]
    exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

/-- Twists compose as the actions at the points do. -/
theorem representationTwist_comp (h : actPoint m τ ≫ actAt m τ' = actAt m τ'') :
    representationTwist X m τ ≫ representationTwist X m τ' = representationTwist X m τ'' := by
  refine (postcompAt_comp _ _).trans
    (congrArg mappingFibration.postcompAt (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)))
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (twistAt_left m τ'))).trans
      (Eq.trans ?_ (twistAt_left m τ'').symm)
    rw [← h, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ actAt m τ') (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans (twistAt_left m τ)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans (pullback.lift_snd _ _ _).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans ?_
    exact (Over.w (moveWithPoint _)).trans (pullback.lift_snd _ _ _).symm

end LanglandsTheory

end
