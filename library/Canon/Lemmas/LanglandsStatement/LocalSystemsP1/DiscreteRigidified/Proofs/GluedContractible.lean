/-
Rigidified glued families are contractible over discrete algebras.
-/
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.GluedCharts
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.Contractible
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ProjectiveLineCharts

/-!
# Rigidified glued families on the projective line over discrete algebras

When the loops of the classifying stack at the trivial torsor are `G`, torsors are its points over
algebras, so the pairs of local systems on the two charts with a path on the overlap and a
trivialisation at one form a point over every discrete algebra.

## Main results

* `LanglandsStatement.ProjectiveLine.isWeakEquivalence_toUnit_algebraFibre_glued`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat Opposite
open InfinityCat.LeftLocalization (sliceEnd leftFibrations_sliceEnd)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Rigidified glued families are contractible over discrete algebras.** -/
theorem isWeakEquivalence_toUnit_algebraFibre_glued
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : SSet.IsUniversalMapTo IsDerivedStack η)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)))
    (B : CommDGAlgCat.{u} k) (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (toUnit (algebraFibre (pathFibreProduct
      (pathFibreProduct.fst
        (mappingFibration.precomp
          (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) BG.obj)
        (mappingFibration.precomp
          (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) BG.obj) ≫
        mappingFibration.evalSection (pointSection (chartLineOne k)) BG.obj)
      (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj)) B)) := by
  have := animatedAlgebras.quasicategory k
  have := BG.property.innerFibration
  have : SSet.Quasicategory BG.obj.left := SSet.quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise (H := H) hT hη hloop
  exact isWeakEquivalence_toUnit_algebraFibre_rigidified_glued
    (IsPullback.of_hasPullback (chartIncl k 0) (chartIncl k 1)) (range_chartIncl_union k) BG
    (restricts_unitArrows_of_isDerivedStack hT hη.2.1) (chartLineOne k)
    (T := Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom))
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _)
      BG.property) _
    (fun R => isWeakEquivalence_toUnit_fibre_rigidified R η ψ hψη hψ hT) hB

end LanglandsStatement.ProjectiveLine

end
