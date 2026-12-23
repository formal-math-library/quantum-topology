import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCEvaluation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Sheaves at an initial simplicial point

When the simplicial points of a prestack have an initial vertex, evaluation there is an
equivalence, with the tensor products, from the sheaves to the modules over the algebra of that
vertex.  On the point this vertex is the ground ring.

## Main results

* `FurtherTheory.SimplicialQCohInitial.isEquivalence_qcEvaluation`
* `FurtherTheory.SimplicialQCohInitial.exists_initial_point`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory.SimplicialQCohInitial

variable {k : Type u} [CommRing k]

/-- **Evaluation at an initial simplicial point is an equivalence**, with the tensor products, to
the modules over its algebra. -/
theorem isEquivalence_qcEvaluation (Y : Prestack k)
    (y : (simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) (hy : IsStronglyInitial y) :
    IsEquivalence (qcEvaluation Y y) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  let b := (simplicialPointsOf.algebra Y).app _ y
  let g := simplicialPointsOf.algebra Y ▷ NFin.{u + 1}
  have hg : lift (SSet.const y) (𝟙 NFin.{u + 1}) ≫ g = lift (SSet.const b) (𝟙 _) := by
    rw [lift_whiskerRight, const_comp]
  obtain ⟨e, -, het, he⟩ := hq.1.exists_evaluation_trivialFibration_of_isStronglyInitial
    hy (g := g) (by rw [hg]; exact isPullback_familyFibre (simplicialModuleFamilyProj k) b)
  have h : e = qcEvaluation Y y := by
    refine (cancel_mono
      (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1}) b).ι).1 ?_
    exact het.trans (qcEvaluation_ι Y y).symm
  have := (hq.2 b).isCoCartesianFibration.1
  have : Quasicategory (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1}) b :
      SSet.{u + 1}) :=
    quasicategory_of_innerFibration (familyFibreProj (simplicialModuleFamilyProj k) b)
  have := (isSymmetricMonoidal_qcProj hq Y).isCoCartesianFibration.1
  have : Quasicategory (QCTensor Y : SSet.{u + 1}) := quasicategory_of_innerFibration (qcProj Y)
  have : Quasicategory (coCartesianSections (simplicialModuleFamilyProj k) g : SSet.{u + 1}) :=
    ‹Quasicategory (QCTensor Y : SSet.{u + 1})›
  exact h ▸ isEquivalence_of_trivialFibration e fun n =>
    he _ (MorphismProperty.monomorphisms.infer_property _)

variable (k) in
/-- The ground ring is an initial simplicial point of the point. -/
theorem exists_initial_point :
    ∃ y : (simplicialPointsOf (point k) : SSet.{u + 1}) _⦋0⦌,
      (simplicialPointsOf.algebra (point k)).app _ y = nerveEquiv.symm (point.groundRing k) ∧
        IsStronglyInitial y := by
  have := point.isIso_algebra k
  obtain ⟨v, hv⟩ := ((isIso_iff_bijective ((simplicialPointsOf.algebra (point k)).app
    (op ⦋0⦌))).1 inferInstance).2 (nerveEquiv.symm (point.groundRing k))
  refine ⟨v, hv, (isStronglyInitial_app_iff_of_isIso (simplicialPointsOf.algebra (point k)) v).1 ?_⟩
  rw [hv]
  exact fun n σ hσ => nerve_boundary_extension_of_isInitial (point.isInitialGroundRing k) n σ hσ

end FurtherTheory.SimplicialQCohInitial

end
