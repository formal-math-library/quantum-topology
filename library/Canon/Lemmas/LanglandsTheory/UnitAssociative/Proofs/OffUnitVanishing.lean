import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.UnitSection
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeValueReductive
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OffUnitValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OneStepTransport
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TopVanishing

/-!
# The image of the trivial representations has no values off the unit locus

A map of families to the half-twisted crystals that keeps values carries the trivial
representations to a section whose edges are locally coCartesian, so have universal values.  The
inert map to a step has one input over its output, so the move over it is a quasi-isomorphism at
single inputs.  Hence, given injective triples, a perverse value of that section at one point that
is the delta crystal at rational points has no values off the unit locus.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions and results

* `LanglandsTheory.UnitAssociative.unitImage`: the image of the trivial representations;
* `LanglandsTheory.UnitAssociative.isUniversalValue_unitImage`: its values are universal;
* `LanglandsTheory.UnitAssociative.isQuasiIsoAt_inertMove`,
  `LanglandsTheory.UnitAssociative.isCoCartesianEdge_inertMove`: its moves over inert maps;
* `LanglandsTheory.UnitAssociative.forall_homologyVanishes_offUnit_unitImage`: no values off the
  unit locus.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Koszul InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.FactorisationOperation SSet LanglandsSpectral
open LanglandsTheory.Translations (stepsOperation)

noncomputable section

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- The image of the trivial representations in the crystals on the local Hecke spaces. -/
abbrev unitImage : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k) :=
  unitRepresentations X BG ≫ S ≫ (automorphicFamily k H X).ι

variable {S}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- It lies over the operators. -/
theorem unitImage_proj
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) :
    unitImage S ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k) = 𝟙 _ :=
  (Category.assoc _ _ _).trans ((congrArg (unitRepresentations X BG ≫ ·)
    ((Category.assoc _ _ _).trans hS.choose)).trans (unitRepresentations_proj X BG))

variable (hH : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hH in
/-- **Its values are universal** over every operator, at every output. -/
theorem isUniversalValue_unitImage (σ : ComposableArrows FactorisationOperad.{u + 1} 1)
    (r : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 1)).card) :
    IsUniversalValue (isCorrespondenceSection_sectionAt (unitImage S) (unitImage_proj hS) σ)
      (pushHom r) (𝟙 _) := by
  let e := (unitRepresentations X BG ≫ S).app (op ⦋1⦌) σ
  have he : IsLocallyCoCartesianEdge (automorphicFamily.proj k H X) e :=
    hS.choose_spec.1 _ (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
      (isCoCartesianEdge_unitRepresentations X BG σ).fillsHornsOverEdge)
  exact (congrArg (IsUniversalEdge (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k)) (exists_sectionAt (unitImage S) (unitImage_proj hS) σ).choose_spec).mp
      (isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive hH he) r

include hH in
/-- **The move over the inert map to a step is a quasi-isomorphism at a single input.** -/
theorem isQuasiIsoAt_inertMove {p : ℕ} (i : Fin (p + 1))
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))) :
    ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
        (sectionAt (unitImage S) (unitImage_proj hS) (inertChain.{u} i)))).indexHom j = {c} →
      ((levelEdgeMap ((inertMove i a ha).map
        (sectionAt (unitImage S) (unitImage_proj hS) (inertChain.{u} i)))).maps j).IsQuasiIsoAt
          c :=
  fun _ _ hc => isQuasiIsoAt_moveEdge_of_uniqueInputs hH (σ := inertChain.{u} i) (r := (0 : Fin 1))
    (fun _ _ hp hq => ((stepInert_index_eq_some.{u} i).1 hp).trans
      ((stepInert_index_eq_some.{u} i).1 hq).symm)
    (isCorrespondenceSection_sectionAt (unitImage S) (unitImage_proj hS) (inertChain.{u} i))
    (isUniversalValue_unitImage hH hS (inertChain.{u} i) (0 : Fin 1)) a ha hc

include hH in
/-- **The move over the inert map to a step is coCartesian.** -/
theorem isCoCartesianEdge_inertMove (i : Fin 2)
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((sectionAt (unitImage S) (unitImage_proj hS) (inertChain.{u} i)).app _
        (inertMove i a ha).edge) :=
  isCoCartesianEdge_moveEdge_of_uniqueInputs hH (σ := inertChain.{u} i) (r := (0 : Fin 1))
    (fun _ _ hp hq => ((stepInert_index_eq_some.{u} i).1 hp).trans
      ((stepInert_index_eq_some.{u} i).1 hq).symm)
    (isCorrespondenceSection_sectionAt (unitImage S) (unitImage_proj hS) (inertChain.{u} i))
    (isUniversalValue_unitImage hH hS (inertChain.{u} i) (0 : Fin 1)) a ha

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)
  {hM : ((unitImage S).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))).1 =
    ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

open UnitSupport in
include hH in
/-- **No values off the unit locus** for the image of the trivial representations of a map that
keeps values, given injective triples. -/
theorem forall_homologyVanishes_offUnit_unitImage
    (hperverse : IsShiftedPerverse ((unitImage S).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))) hM)
    (hdelta : ∀ x, IsDeltaAtUnit P ((unitImage S).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))) hM x)
    (htriples : HasInjectiveTriples P (unitImage S) (unitImage_proj hS))
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈ offUnit) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction _ hM) y).obj i
      ).toDGModule.HomologyVanishes n :=
  forall_homologyVanishes_offUnit hH P hperverse hdelta
    (fun R hR z hz c m l hc hl hl₀ hs => forall_homologyVanishes_top P (unitImage S)
      (unitImage_proj hS) hH hdelta rfl (leftFibrations_chains (X := X) hH).1
      (isQuasiIsoAt_inertMove hH hS) htriples R hR z hz c m l hc hl hl₀ hs) y hy n

end LanglandsTheory.UnitAssociative

end
