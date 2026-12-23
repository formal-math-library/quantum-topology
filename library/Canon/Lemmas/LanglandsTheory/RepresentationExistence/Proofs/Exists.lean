import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.TorsorValues
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# Representations give sheaves and objects

For a classifying stack `pt/G`, every representation of `Gᵐ` has a sheaf on the power of the
stack, and every representation of `Gⁿ⁺¹` gives an object over the one-colour tuple of `n + 1`
labels: the pullback of its sheaf along the bundles at the marked points.

## Main results

* `LanglandsTheory.exists_isRepresentationSheaf`;
* `LanglandsTheory.exists_isGivenByRepresentation`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **Every representation has a sheaf** on the power of the classifying stack. -/
theorem exists_isRepresentationSheaf (hη : IsClassifyingStack k H η) {m : ℕ}
    (V : PowerRepresentation k H m) :
    ∃ E : (Prestack.QCoh (prestackPower BG m) : SSet.{u + 1}) _⦋0⦌,
      IsRepresentationSheaf (powerClassifyingMap η m) V E := by
  obtain ⟨E, S, ⟨α⟩, hA⟩ := exists_sheaf_actionClasses hη V
  exact ⟨E, isRepresentationSheaf_of_lifts α (isEquivalence_toAnimated k) hA⟩

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (n : ℕ)

/-- A sheaf on the power of a prestack, pulled back along the bundles at the marked points, is a
sheaf on the spaces over the one-colour tuple. -/
theorem markedEvaluation_sectionMap
    (E : (Prestack.QCoh (prestackPower BG (n + 1)) : SSet.{u + 1}) _⦋0⦌) :
    (markedEvaluation X BG n ≫ Prestack.sectionMap _ E) ≫ moduleFamilyProj k =
      lift (wholePartPoints.algebra X BG n) (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [Category.assoc, Prestack.sectionMap_proj, comp_lift, SSet.comp_const]
  refine congrArg (lift · _) ?_
  simp only [markedEvaluation, toDgPoints]
  erw [SSet.Subcomplex.lift_ι_assoc]
  exact lift_snd _ _

/-- **Every representation gives an object.** -/
theorem exists_isGivenByRepresentation (hη : IsClassifyingStack k H η)
    (V : PowerRepresentation k H (n + 1)) :
    ∃ F : (sheafFamily (representationPoints.toOperation X BG)
        (representationPoints.toAlgebras X BG)) _⦋0⦌,
      IsGivenByRepresentation X η n V F := by
  obtain ⟨E, hE⟩ := exists_isRepresentationSheaf hη V
  refine ⟨⟨wholeVertex n, markedEvaluation X BG n ≫ Prestack.sectionMap _ E, ?_,
    fun e _ => ?_⟩, rfl, E, hE, ?_⟩
  · rw [markedEvaluation_sectionMap, partPoints.base]
    refine congrArg (lift _) ?_
    rw [RepresentationFamilyFixtures.toFinPtd_vertex]
    ext d x
    rfl
  · exact Prestack.isCoCartesianEdge_sectionMap E ((markedEvaluation X BG n).app _ e)
  · have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
    exact (Category.id_comp (markedEvaluation X BG n ≫ Prestack.sectionMap _ E)).symm ▸
      CatTransfer.areNaturallyEquivalentOver_rfl (q := moduleFamilyProj k) _

end LanglandsTheory

end
