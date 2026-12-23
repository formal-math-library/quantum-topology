import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.Proofs.PointPerfect
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.LanglandsStatement.LocalSystem

/-!
# Global sections on local systems and complexes

Pullback from the point to a perfect Artin stack has a right adjoint, every right adjoint
preserves small colimits, and a complex may be moved out of the sections of a tensor product.
Local systems for a connected reductive group on a curve form such a stack, so global sections on
them are linear over complexes.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition
3.10; Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.exists_globalSections`: for a perfect Artin stack.
* `LanglandsTheory.exists_globalSections_localSystems`: for local systems.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsStatement

namespace LanglandsTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Global sections on a perfect Artin stack**: pullback from the point has a right adjoint,
every right adjoint preserves small colimits and satisfies the projection formula. -/
theorem exists_globalSections {Y : Prestack k} (hY : IsPerfectArtinStack Y) :
    (∃ Γ : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq (point k)),
      Nonempty (InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq Y)
          (isSymMonFunctor_pullback hq (toPoint Y))) Γ)) ∧
    ∀ (Γ : underlyingQCat (qcohMonoidal hq Y) ⟶ underlyingQCat (qcohMonoidal hq (point k)))
      (adj : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq Y)
          (isSymMonFunctor_pullback hq (toPoint Y))) Γ),
      SSet.PreservesSmallColimits.{u} Γ.hom ∧
        SatisfiesProjectionFormula (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq Y)
          (isSymMonFunctor_pullback hq (toPoint Y)) adj := by
  have hP := isPerfectArtinStack_pointPrestack k
  obtain ⟨G, hG⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange (toPoint Y)
    (underlyingQCat (qcohMonoidal hq Y)).property
    (underlyingQCat (qcohMonoidal hq (point k))).property hY hP
  refine ⟨⟨G, hG⟩, fun Γ adj => ⟨?_, ?_⟩⟩
  · exact preservesSmallColimits_of_adjunction hq exists_isPresentable_moduleCategory
      isStableCategory_moduleCategory exists_adjunction_baseChange (toPoint Y)
      (underlyingQCat (qcohMonoidal hq Y)).property
      (underlyingQCat (qcohMonoidal hq (point k))).property adj hY hP
  · exact satisfiesProjectionFormula_pullback hq (fun R => isSymmetricMonoidal_modProj R)
      exists_isPresentable_moduleCategory isStableCategory_moduleCategory
      (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
      (toPoint Y) hY hP adj

/-- **Global sections on local systems** of a connected reductive group are linear over
complexes. -/
theorem exists_globalSections_localSystems [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) :
    (∃ Γ : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
        underlyingQCat (qcohMonoidal hq (point k)),
      Nonempty (InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq (point k))
          (D := qcohMonoidal hq (localSystems X BG))
          (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) Γ)) ∧
    ∀ (Γ : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
        underlyingQCat (qcohMonoidal hq (point k)))
      (adj : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq (point k))
          (D := qcohMonoidal hq (localSystems X BG))
          (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) Γ),
      SSet.PreservesSmallColimits.{u} Γ.hom ∧
        SatisfiesProjectionFormula (C := qcohMonoidal hq (point k))
          (D := qcohMonoidal hq (localSystems X BG))
          (isSymMonFunctor_pullback hq (toPoint (localSystems X BG))) adj :=
  have : Algebra.Smooth k H := hG.1
  exists_globalSections hq (LanglandsSpectral.isPerfectArtinStack_localSystems hG hη)

end LanglandsTheory

end
