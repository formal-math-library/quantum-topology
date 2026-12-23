import Canon.DerivedGeometry.DeRhamPrestack
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCEvaluation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.FamilyTensor.GlobalSections
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# Dualisable sheaves are those with perfect values

A sheaf on a prestack is dualisable exactly when at every simplicial point its value is a
dualisable, that is perfect, module over the algebra of the point: dualisability is tested
pointwise (Ben-Zvi, Francis and Nadler, Proposition 3.6).

## Main results

* `DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf`.
* `DerivedGeometry.FurtherTheory.isDualisable_iff_forall_isDualisable_qcValue`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.Operators
open scoped Cardinal

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k]

/-- The simplicial points of a prestack form a quasicategory. -/
theorem quasicategory_simplicialPointsOf (Y : Prestack k) :
    Quasicategory (Prestack.simplicialPointsOf Y : SSet.{u + 1}) := by
  have h : leftFibrations (Prestack.simplicialPointsOf.algebra Y) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct Y.proj (animatedAlgebras.ofSimplicialAlgebraFunctor k)) Y.property
  have := leftFibrations.innerFibration h
  exact quasicategory_of_innerFibration (Prestack.simplicialPointsOf.algebra Y)

/-- A module that a sheaf has in the total space at a point is its value there. -/
theorem eq_qcValue (Y : Prestack k) (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    (x : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌)
    (v : (underlying (familyFibreProj (simplicialModuleFamilyProj k)
      ((Prestack.simplicialPointsOf.algebra Y).app _ y)) : SSet.{u + 1}) _⦋0⦌)
    (hv : v.1.1 = (coCartesianSectionsEval (simplicialModuleFamilyProj k)
      (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y).app _ x.1) :
    v = (qcValue Y y).app _ x := by
  have e := congrArg (fun m => m.app (op ⦋0⦌) x.1) (Prestack.qcEvaluation_ι Y y)
  simp only [NatTrans.comp_app_apply] at e
  refine Subtype.ext (Subtype.ext (hv.trans ?_))
  exact e.symm

/-- A sheaf is dualisable exactly when its value at every simplicial point is a dualisable
module. -/
theorem isDualisable_iff_forall_isDualisable_qcValue (Y : Prestack k)
    (x : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌) :
    IsDualisable (Prestack.qcProj Y) x ↔
      ∀ y, IsDualisable (familyFibreProj (simplicialModuleFamilyProj k)
        ((Prestack.simplicialPointsOf.algebra Y).app _ y)) ((qcValue Y y).app _ x) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let D : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌ →
      SymmetricMonoidalInfinityCategory.{u + 1} := fun y =>
    ⟨_, familyFibreProj (simplicialModuleFamilyProj k)
      ((Prestack.simplicialPointsOf.algebra Y).app _ y), hq.2 _⟩
  refine ⟨fun hx y => isDualisable_map (C := Prestack.qcMonoidal hq Y)
      (D := D y) (Prestack.isSymMonFunctor_qcEvaluation hq Y y) hx, fun h => ?_⟩
  have := quasicategory_simplicialPointsOf Y
  let t : ∀ y, (D y).total ⟶ simplicialModuleFamily k := fun y =>
    (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ _)
      ((Prestack.simplicialPointsOf.algebra Y).app _ y)).ι
  refine familyOver.isDualisable_of_forall_value hq
    (f := Prestack.simplicialPointsOf.algebra Y) (D := D) (t := t)
    (fun y => isPullback_familyFibre _ _) x fun y v hv => ?_
  rw [eq_qcValue Y y x v hv]
  exact h y

end DerivedGeometry.FurtherTheory

end
