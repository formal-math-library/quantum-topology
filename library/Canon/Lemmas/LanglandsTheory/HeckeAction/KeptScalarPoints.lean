import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.KeptColourPoints
import Canon.Lemmas.LanglandsTheory.Tori.ScalarFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.ScalarPoints

/-!
# The points over a scalar operation are the scalar points

The points of the automorphic spaces over an operation with a scalar output are those of the
scalars.  As the base of both is a left fibration, the two are equivalent over it, which is the
hypothesis of descent to the scalar positions.

## Main results

* `LanglandsTheory.isEquivalenceOver_keptPointsAt_keptScalarDgPoints`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsSpectral (operationPoints)

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The kept scalar points are equivalent over the algebras to the points over their
operation.** -/
theorem isEquivalenceOver_keptPointsAt_keptScalarDgPoints
    (κ : KeptOperation HeckeActionOperad.scalarEmbedding.{u + 1}) :
    IsEquivalenceOver
      (operationPoints.base
        (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
          (toAnimated k) ≫ fst _ _)
        (pullback.snd (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
          (toAnimated k)) _)
      (operationPoints.base (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) _)
      (keptPointsAt HeckeActionOperad.scalarEmbedding (keptScalarDgPoints χ hχ)
        (keptScalarDgPoints_operations χ hχ) κ) := by
  have := mono_of_scalarPoints _ (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
  have : (KeptOperation.toWhole HeckeActionOperad.scalarEmbedding.{u + 1}).Faithful :=
    ⟨fun e => e⟩
  have : IsIso (keptPointsAt HeckeActionOperad.scalarEmbedding (keptScalarDgPoints χ hχ)
      (keptScalarDgPoints_operations χ hχ) κ) := by
    refine isIso_keptPointsAt _ _ _ (SatakeTheory.exists_keptScalarDgPoints_eq χ hχ) (fun h => ?_) κ
    exact nerveMap_app_injective (KeptOperation.toWhole HeckeActionOperad.scalarEmbedding.{u + 1})
      scalarOperation_whole_injective (op ⦋_⦌) h
  exact @isEquivalenceOver_keptPointsAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (keptScalarDgPoints χ hχ)
    (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) κ this
    (leftFibrations_operationPoints_base leftFibrations_scalarPairs _)

end LanglandsTheory

end
