import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ChartPoint
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ConstantFamilies
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.OverlapFamily
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Proofs.OverlapLoops

/-!
# Loops of rigidified families on the charts of the line

Over `T ⊕ N[n]`, `n ≥ 2`, the families on the line and on the overlap of the two charts rigidified
at a rational point have connected loops at the rigidified constant family.

## Main results

* `LanglandsStatement.ProjectiveLine.subsingleton_π₀_loops_rigidified_chartLine`
* `LanglandsStatement.ProjectiveLine.subsingleton_π₀_loops_rigidified_overlap`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {Z : Prestack k} (hT : InfinityCat.IsEquivalence (toAnimated k))
  (η : classifyingPoints k H ⟶ Z.obj)
  (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η))
      (InfinityCat.arrowTarget Z.obj.left) ≫ InfinityCat.arrowSource Z.obj.left)
    ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
  (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
    Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

include hT hloop in
/-- **Connected loops of rigidified families on the line over `T ⊕ N[n]`.** -/
theorem subsingleton_π₀_loops_rigidified_chartLine
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ chartLine k) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (SSet.π₀ (HigherCat.hoPullback
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k T N (n : ℕ))))
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k T N (n : ℕ)))))) := by
  have : LocallyOfFiniteType (chartLine k).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      ((RingHom.finiteType_algebraMap (A := k) (B := MvPolynomial (Fin 1) k)).2 inferInstance)
  have : IsSeparated (chartLine k).hom := inferInstanceAs (IsSeparated (Spec.map _))
  exact subsingleton_π₀_loops_rigidified_pointSection hT (isReducedCoordinate_chartLine k)
    isChartPoint_taut FormalLine.mem_range_of_derivation_taut η hloop τ p T N hn

include hT hloop in
/-- **Connected loops of rigidified families on the overlap over `T ⊕ N[n]`.** -/
theorem subsingleton_π₀_loops_rigidified_overlap
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ pullback (chartIncl k 0) (chartIncl k 1))
    {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (SSet.π₀ (HigherCat.hoPullback
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k T N (n : ℕ))))
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k T N (n : ℕ)))))) := by
  obtain ⟨_, _⟩ := isSeparated_and_locallyOfFiniteType_overlap k
  exact subsingleton_π₀_loops_rigidified_pointSection hT (isReducedCoordinate_overlap k)
    isChartPoint_puncturedTaut
    (fun D hD => FormalLine.mem_range_of_derivation_puncturedTaut D hD) η hloop τ p T N hn

end LanglandsStatement.ProjectiveLine

end
