import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.MoveTensor
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepCuts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitStepMoves

/-!
# The move of two steps at a point of the unit locus over a field

Over a field the move of two steps to the convolution is a tensor product on homology at the
points whose steps are one point of the unit locus, as soon as the universal map of sheaves is
invertible at the dg points where the first step is trivial.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.bijective_unaryClass_of_invertibleValue`: invertible values, bijective on classes;
* `LanglandsTheory.UnitAssociative.pairMovesTensor_of_values`: the move.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  InfinityCat.Operators ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsStatement.FactorisationOperation
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.Translations (stepsOperation)

namespace LanglandsTheory

/-- **An invertible value of a map of sheaves is bijective on classes.** -/
theorem bijective_unaryClass_of_invertibleValue {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hR : (Prestack.dgPoints.algebra Y).app _ y = algebraVertex R)
    {v w : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w)
    (h : (moduleFamily k).IsInvertibleEdge (valueEdgeAt hR e).edge) {p p₁}
    (hd : fibre (levelEdgeMap (valueEdgeAt hR e)).indexHom p₁ = {p}) (N : ℤ) :
    Function.Bijective (unaryClass (levelEdgeMap (valueEdgeAt hR e)) p₁ hd N) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := quasicategory_moduleFamily (k := k)
  have hA : moduleCategoryIncl R ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
  refine bijective_unaryClass_of_isQuasiIsoAt _ hd (isQuasiIsoAt_of_coCartesian _
    (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k) _ h) ?_ hd) N
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hA (op ⦋1⦌))
    ((e.map (Prestack.pointValue hR)).edge)
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hA (op ⦋0⦌))
    ((Prestack.pointValue hR).app _ v)
  exact h₁.trans ((SSet.σ_naturality_apply (SSet.const (algebraVertex R)) 0 _).trans
    (congrArg ((DGAlgebra k).σ 0) h₀.symm))

namespace UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hW : SSet.leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

include hR hR' hW in
/-- **The move of two steps is a tensor product on homology where the steps are one point of the
unit locus**, when the universal map of sheaves is invertible where the first step is trivial. -/
theorem pairMovesTensor_of_values
    (hu : IsUniversalValue (isCorrespondenceSection_sectionAt F hF (stepsChain.{u} (p := 1)))
      (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1)) (0 : Fin 1))
      (𝟙 _))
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
              (isCorrespondenceSection_sectionAt F hF _)))) m.1,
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
        (moduleFamily k).IsInvertibleEdge (valueEdgeAt hv d).edge)
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hB : IsFieldAlgebra B)
    {G : (grassmannianGerbe k H X 0).obj} (hG : G ∈ UnitLocus.unitLocus k H X 0) :
    PairMovesTensor F hF (algebraVertex B) G.obj.point := by
  intro b hb Y hY hbB hsteps
  have hc := isPullback_localChains k H X
  obtain ⟨T, -, -⟩ := exists_partTransport_transport_chains hR @hR' hc hW
    (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1)) (0 : Fin 1))
  obtain ⟨v, hvb⟩ := exists_fibrePoint hR @hR' hc hW _ b hb
  obtain ⟨hwσ, hTa, hT₁, hw₀⟩ :=
    transportPath_data T ((Hecke.fibreSpaceIso hR @hR' hc hW _).hom.app _ v) rfl
  refine isHomologyTensor_move_of_values hR @hR' hc hW (σ := stepsChain.{u} (p := 1))
    (r := (0 : Fin 1)) F hF hu ⟨(0 : Fin 2), rfl⟩ hB b _ _ ?_ (hT₁.trans hvb) hw₀ hwσ hb ?_
  · exact hTa.trans (congrArg _ ((congrArg _ hvb).trans hbB))
  intro m n d x θ hx hθ hθp hd v' hv hvb' p p₁ hdf N
  subst hx
  refine bijective_unaryClass_of_invertibleValue hv d (hvalue d hd θ hθp hθ hv ?_) hdf N
  have hc' : chainsOf b = ComposableArrows.mk₀ (ClassicalPrestack.classicalPointAt v').1 := by
    rw [← hvb']
    exact (chains_fibrePoint hR @hR' hc hW _ v').trans (ComposableArrows.ext₀ rfl)
  have hYv : Y = (ClassicalPrestack.classicalPointAt v').1 :=
    congrArg (fun C : ComposableArrows _ 0 => C.obj 0) (hY.symm.trans hc')
  have key : ∀ {Z : RootedChainPoint.{u, u + 1} k H X} (_ : Y = Z)
      (e : stepsOperation.{u} 1 = Z.chain.operation), FirstStepExtends Z.chain e := by
    rintro _ rfl e
    exact firstStepExtends_of_isStep hG (hsteps 0) e
  exact key hYv _

end UnitAssociative

end LanglandsTheory

end
