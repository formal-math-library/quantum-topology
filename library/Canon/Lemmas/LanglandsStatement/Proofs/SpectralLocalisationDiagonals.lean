import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.LanglandsStatement.SpectralLocalisation
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.InfinityCat.LeftExchange
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.LanglandsStatement.RestrictionSquares

/-!
# Left adjoints along diagonals in spectral localisation

If the diagonals `(X^J)_dR ⟶ (X^I)_dR` of surjections and the maps of the powers to the point are
universally left adjointable, so are their base changes to `W_{X^I}` and to local systems with
tuples.  Hence restrictions to diagonals and pullback from `Maps(X_dR, W)` have left adjoints, and
pullback along restriction to tuples commutes with those of the diagonals.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `LanglandsStatement.exists_adjunction_spreadSheaves_map`,
  `LanglandsStatement.exists_adjunction_sheavesWithTuples_map`,
  `LanglandsStatement.exists_adjunction_forgetTuple`: the left adjoints.
* `LanglandsStatement.exists_universal_edge_evaluation`: the exchange.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (hQ : ∀ Y : Prestack k, Quasicategory (QCoh Y : SSet.{u + 1}))
  (hdiag : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
    IsUniversallyLeftAdjointable (tuplesDiagonal X (ULift.down f).toFun))

/-- The diagonal of a map of spread prestacks is a left fibration on points. -/
theorem leftFibrations_spreadDiagonal {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    SSet.leftFibrations (spreadDiagonal X W (ULift.down f).toFun).hom.left :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_spreadDiagonal X W (ULift.down f).surjective).flip
    (isDiscreteLeftFibration_tuplesDiagonal X (ULift.down f).toFun).leftFibrations

include hdiag in
/-- The diagonals of spread prestacks are universally left adjointable. -/
theorem isUniversallyLeftAdjointable_spreadDiagonal {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    IsUniversallyLeftAdjointable (spreadDiagonal X W (ULift.down f).toFun) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  exact (hdiag f).of_isPullback (a := spreadProj X W _) (g := spreadProj X W _)
    (isDiscreteLeftFibration_tuplesDiagonal X _).leftFibrations
    (isPullback_spreadDiagonal X W (ULift.down f).surjective).flip

include hdiag in
/-- **Restrictions to diagonals have left adjoints.** -/
theorem exists_adjunction_spreadSheaves_map {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    ∃ l : (⟨(spreadSheaves X W).obj J, hQ _⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(spreadSheaves X W).obj I, hQ _⟩,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk ((spreadSheaves X W).map f) :
        (⟨(spreadSheaves X W).obj I, hQ _⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(spreadSheaves X W).obj J, hQ _⟩)) :=
  (isUniversallyLeftAdjointable_spreadDiagonal X W hdiag f).exists_adjunction_underlyingPullback
    (hQ _) (hQ _)

include hdiag in
/-- **Changes of tuples have left adjoints.** -/
theorem exists_adjunction_sheavesWithTuples_map {I J : SurjectionIndex.{u}} (f : I ⟶ J) :
    ∃ l : (⟨(sheavesWithTuples X W).obj J, hQ _⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(sheavesWithTuples X W).obj I, hQ _⟩,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk ((sheavesWithTuples X W).map f) :
        (⟨(sheavesWithTuples X W).obj I, hQ _⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(sheavesWithTuples X W).obj J, hQ _⟩)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  exact ((isUniversallyLeftAdjointable_spreadDiagonal X W hdiag f).of_isPullback
    (a := restrictToTuple X W _) (g := restrictToTuple X W _)
    (leftFibrations_spreadDiagonal X W f)
    (isPullback_restrictToTuple X W
      (ULift.down f).surjective).flip).exists_adjunction_underlyingPullback (hQ _) (hQ _)

/-- **Pullback from `Maps(X_dR, W)` to tuples has a left adjoint**, the powers being left
adjointable over the point. -/
theorem exists_adjunction_forgetTuple
    (hpt : ∀ I : SurjectionIndex.{u},
      IsUniversallyLeftAdjointable (toPoint (tuplesDeRham X (ULift.down I).carrier)))
    (I : SurjectionIndex.{u}) :
    ∃ l : (⟨(sheavesWithTuples X W).obj I, hQ _⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(QCoh (localSystems X W) : SSet.{u + 1}), hQ _⟩,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk
        (underlyingPullback (forgetTuple X W (ULift.down I).carrier)))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  let p : localSystemsWithTuples X W (ULift.down I).carrier ⟶
      tuplesDeRham X (ULift.down I).carrier :=
    ObjectProperty.homMk (Over.homMk (Limits.pullback.snd _ _) rfl)
  exact ((hpt I).of_isPullback (a := p) (g := toPoint (localSystems X W))
    (tuplesDeRham X (ULift.down I).carrier).property
    (isPullback_forgetTuple X W _).flip).exists_adjunction_underlyingPullback (hQ _) (hQ _)

include hdiag hQ in
/-- **The exchange of restriction to tuples with the diagonals.** -/
theorem exists_universal_edge_evaluation {I J : SurjectionIndex.{u}} (f : I ⟶ J)
    (y : ((spreadSheaves X W).obj J) _⦋0⦌) :
    ∃ (x : ((spreadSheaves X W).obj I) _⦋0⦌) (η : Edge y (((spreadSheaves X W).map f).app _ x))
      (η' : Edge (((evaluationTransformation X W).app J).app _ y)
        (((sheavesWithTuples X W).map f).app _
          (((evaluationTransformation X W).app I).app _ x))),
      η'.edge = ((evaluationTransformation X W).app J).app _ η.edge ∧
      (SSet.Truncated.mapHomotopyCategory
          ((truncation 2).map ((spreadSheaves X W).map f))).IsUniversalArrowTo
        (M := HomotopyCategory.mk y) (N := HomotopyCategory.mk x)
        (HomotopyCategory.homMk η.toTruncated) ∧
      (SSet.Truncated.mapHomotopyCategory
          ((truncation 2).map ((sheavesWithTuples X W).map f))).IsUniversalArrowTo
        (M := HomotopyCategory.mk (((evaluationTransformation X W).app J).app _ y))
        (N := HomotopyCategory.mk (((evaluationTransformation X W).app I).app _ x))
        (HomotopyCategory.homMk η'.toTruncated) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hu := isUniversallyLeftAdjointable_spreadDiagonal X W hdiag f
  obtain ⟨L, ⟨adj⟩⟩ := hu.exists_adjunction_underlyingPullback (hQ _) (hQ _)
  exact (hu.isLeftAdjointableAt_field (𝟙 _)).exists_universal_edge_of_isPullback
    (fun M => ⟨_, _, adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit M⟩) hQ
    (leftFibrations_spreadDiagonal X W f)
    (isPullback_restrictToTuple X W (ULift.down f).surjective).flip y

end LanglandsStatement

end
