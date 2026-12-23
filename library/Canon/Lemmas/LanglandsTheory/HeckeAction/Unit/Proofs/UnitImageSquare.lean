import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialSteps
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitCrystalIdempotent
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitTupleSteps
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.PairCoCartesian
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitImageValues

/-!
# The image of the trivial representations along the unit section is idempotent

A point of the Grassmannian with trivial modification has bundles that agree at its two cuts, so
two steps that are such a point have a trivial first step.  The value of a Satake functor at the
trivial representations is therefore idempotent along the unit section, as soon as the universal
map of sheaves at the convolution is invertible where the first step is trivial.

See more: Gaitsgory's outline for GL(2), on spherical units.

## Main results

* `LanglandsTheory.UnitLocus.cutsExtend_of_isTrivialModification`
* `LanglandsTheory.sheafClass_mul_self_unitCrystal_of_values`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
  LanglandsStatement.FactorisationOperation
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.Hecke (le_topNode)
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.UnitAssociative (stepsChain stepsWhole FirstStepExtends HasUnitValues
  unitImage_app_fst unitImage_proj)

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- **The bundles at the cuts of a point with trivial modification agree.** -/
theorem UnitLocus.cutsExtend_of_isTrivialModification {n : ℕ} {C : RootedGrassmannianPoint k H X n}
    (hC : UnitLocus.IsTrivialModification C) :
    UnitLocus.CutsExtend C.point.chain (ChainPoint.startNode C.isHecke)
      (ChainPoint.endNode C.isHecke) := by
  let A := C.point.chain
  let m₀ : ChainNode A.operation := (ChainPoint.startNode C.isHecke).around Set.univ
  let m₁ : ChainNode A.operation := (ChainPoint.endNode C.isHecke).around Set.univ
  obtain ⟨d, hd⟩ := UnitLocus.exists_discHom A.points (n₀ := m₀) (n₁ := m₁) rfl rfl
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_nodesAgree A (n₀ := m₀) (n₁ := m₁)
    (UnitLocus.startNode_le_offPoints C)
    ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ) rfl rfl rfl
  have hsub : Set.univ ⊆ labelMap (𝟙 A.operation) '' Set.univ :=
    fun j _ => ⟨j, trivial, labelMap_id j⟩
  have h0 := (hT A (𝟙 A) _ _ d hd (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge
    (ChainNode.lift_id _).ge rfl rfl rfl hsub).1
      (UnitLocus.nodesAgree_of_isTrivialModification hC d hd)
  exact ⟨d, hd, (hT A (𝟙 A) (le_topNode C.isHecke _ ∅) (le_topNode C.isHecke _ ∅) d hd
    (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge
    ((le_topNode C.isHecke (ChainPoint.endNode C.isHecke) Set.univ).trans
      (ChainNode.lift_id _).ge) rfl rfl rfl hsub).2 h0⟩

variable [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The value at the trivial representations along the unit section is idempotent**, when the
universal map of sheaves is invertible where the first step is trivial. -/
theorem sheafClass_mul_self_unitCrystal_of_values (hH : HopfAlgebra.IsReductive k H)
    (hS : HasUnitValues P S)
    (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
      (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
      ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
        (RootedChainPoint.toBase k H X).IsHomLift f φ)
    (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
      (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
      (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
        ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)
    (hW : leftFibrations
      (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    (hvalue : ∀ {m : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
        (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
      {n : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
        (Hecke.outputPart (stepsOperation.{u} 1))).deRham : SSet.{u + 1}) _⦋0⦌}
      (d : SSet.Edge m ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
        (operationTransport (RootedChainPoint.toBase k H X) hR hR'
          (Hecke.toOutputPart (stepsOperation.{u} 1))))).app _ n)),
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (operationTransport
          (RootedChainPoint.toBase k H X) hR hR'
          (Hecke.toOutputPart (stepsOperation.{u} 1))))).IsUniversalArrowTo
        (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated) →
      ∀ θ : SSet.Edge ((sectionsPullback (moduleFamilyProj k)
          (Hecke.fibreSpaceIso hR hR' (isPullback_localChains k H X) hW _).hom
          (Hecke.fibreSpaceIso_hom_base hR hR' (isPullback_localChains k H X) hW _)).app _
            (SSet.yonedaEquiv (partValue (stepsWhole.{u} (p := 1))
              (isCorrespondenceSection_sectionAt (UnitAssociative.unitImage S)
                (unitImage_proj hS.1) _)))) m.1,
      (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
        ((SubOperation.toFinPtd (stepsChain.{u} (p := 1))).map
          (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1))
            (0 : Fin 1))) →
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge →
      ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
        {v : (Prestack.dgPoints (operationFibre (RootedChainPoint.toBase k H X) hR hR'
          (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
        (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex R),
        FirstStepExtends (ClassicalPrestack.classicalPointAt v).1.chain
          (ClassicalPrestack.classicalPointAt v).2.symm →
        (moduleFamily k).IsInvertibleEdge (valueEdgeAt hv d).edge) :
    Prestack.sheafClass (unitCrystal hH _ (unitImage_app_fst hS)) *
        Prestack.sheafClass (unitCrystal hH _ (unitImage_app_fst hS)) =
      Prestack.sheafClass (unitCrystal hH _ (unitImage_app_fst hS)) := by
  obtain ⟨ψ, part, span, ζ, hψζ, hψ, hspan, hspanζ, hζ⟩ :=
    exists_tupleUnitSteps (X := X) hH hR hR'
  have key : ∀ {M N : (localHeckeSheaves k H X) _⦋0⦌} (_ : M = N) (hM hN),
      unitCrystal hH M hM = unitCrystal hH N hN := by
    rintro M _ rfl hM hN
    rfl
  have hF : (UnitAssociative.unitImage S).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = _ :=
    (exists_sectionAt _ (unitImage_proj hS.1) (colourChain.{u} 0)).choose_spec
  rw [key hF (unitImage_app_fst hS) rfl]
  refine sheafClass_mul_self_unitSection hH hW _ _
    (fun i a ha => UnitAssociative.isCoCartesianEdge_inertMove hH hS.1 i a ha)
    (fun a ha Y hY G hG hstep => UnitAssociative.isCoCartesianEdge_pairMove_of_values hR hR' hW _ _
      (UnitAssociative.isUniversalValue_unitImage hH hS.1 _ _) hvalue a ha hY fun e =>
        UnitAssociative.firstStepExtends_of_cutsExtend G.obj.isHecke
          (UnitLocus.cutsExtend_of_isTrivialModification hG) (hstep 0) e)
    hψζ hψ hspan hspanζ hζ

end LanglandsTheory

end
