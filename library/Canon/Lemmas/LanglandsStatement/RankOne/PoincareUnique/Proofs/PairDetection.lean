import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LineDetection
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.PairValues
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.SchemePairs

/-!
# Line bundles on products with two classifying stacks

A line bundle of infinite order on a curve is a map from the curve to `pt/𝔾ₘ`.  It detects the line
bundles on the product of a scheme and two copies of `pt/𝔾ₘ`.

## Main results

* `LanglandsSpectral.RankOne.eq_one_of_bundleMap_pair`: both copies at once.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry SSet Simplicial
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack ClassicalLanglands

noncomputable section

namespace LanglandsSpectral.RankOne

open LanglandsStatement.RankOne (gmSpec)
open LanglandsSpectral.RK1 (classifyingGm)
open LanglandsSpectral.CurveClasses (bundleMap)

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {N : X.left.Modules} (hN : N.IsInvertible)
  (hn : ∀ n : ℤ, Scheme.LineClass.mk N hN ^ n = 1 → n = 0)

include hn

/-- **A line bundle on `V × pt/𝔾ₘ × pt/𝔾ₘ`** that is trivial along a line bundle of infinite order
on a curve, in both places, is trivial. -/
theorem eq_one_of_bundleMap_pair {V : Over (Spec (CommRingCat.of k))}
    [IsReduced (V ⊗ gmSpec (CommRingCat.of k)).left]
    [IsReduced ((V ⊗ X) ⊗ gmSpec (CommRingCat.of k)).left] [LocallyOfFiniteType V.hom]
    {M : (QCoh (((schemePrestack V).prod (classifyingGm (CommRingCat.of k))).prod
      (classifyingGm (CommRingCat.of k))).toPrestack : SSet.{u + 1}) _⦋0⦌} (hM : IsLineBundle _ M)
    (h : pullbackClass (toPrestackMap (prodLift (prodLift (schemeMap (fst (V ⊗ X) X ≫ fst V X))
      ((schemeMap (snd (V ⊗ X) X)).comp (bundleMap hN)))
        ((schemeMap (fst (V ⊗ X) X ≫ snd V X)).comp (bundleMap hN)))) (sheafClass M) = 1) :
    sheafClass M = 1 := by
  rw [schemeMap_comp, schemeMap_comp, BasedFunctor.comp_assoc] at h
  have : LocallyOfFiniteType (V ⊗ X).hom := by dsimp; infer_instance
  have h₁ : pullbackClass (toPrestackMap (swapSecond (bundleMap hN) (schemeMap (fst V X))
      (schemeMap (snd V X)))) (sheafClass M) = 1 := by
    rw [pullbackClass_sheafClass]
    refine eq_one_of_bundleMap_scheme hN hn (hM.pullback _) ?_
    rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass, ← toPrestackMap_comp,
      ← pullbackClass_toPrestackMap_congr (nonempty_swapSecond_hom (nonempty_schemePair_fst _ _)
        (nonempty_schemePair_snd _ _) (bundleMap hN)), toPrestackMap_comp,
          ← pullbackClass_pullbackClass, h, map_one]
  refine eq_one_of_bundleMap_timesGm hN hn hM ?_
  rw [← pullbackClass_toPrestackMap_congr (nonempty_swapFirst_hom (nonempty_schemePair_fst _ _)
    (nonempty_schemePair_snd _ _) (bundleMap hN)), toPrestackMap_comp,
      ← pullbackClass_pullbackClass, h₁, map_one]

end LanglandsSpectral.RankOne

end
