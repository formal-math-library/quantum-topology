import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.MoveCoCartesian
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepCuts

/-!
# The move of two steps with trivial first step

At a point of two steps over any algebra the move to the convolution is coCartesian as soon as the
universal map of sheaves is invertible at the dg points where the first step is trivial and the
first step is trivial at the point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.isCoCartesianEdge_pairMove_of_values`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  InfinityCat.Operators ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsStatement.FactorisationOperation
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.Translations (stepsOperation)

namespace LanglandsTheory.UnitAssociative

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

omit [IsAlgClosed k] in
include hR hR' hW in
/-- **The move of two steps is coCartesian where the first is trivial**, when the universal map of
sheaves is invertible there. -/
theorem isCoCartesianEdge_pairMove_of_values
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
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (stepsChain.{u} (p := 1))).obj (stepsWhole (p := 1))))
    {Y : RootedChainPoint.{u, u + 1} k H X} (hY : chainsOf a = ComposableArrows.mk₀ Y)
    (hfirst : ∀ e : stepsOperation.{u} 1 = Y.chain.operation, FirstStepExtends Y.chain e) :
    IsCoCartesianEdge (moduleFamilyProj k) ((sectionAt F hF (stepsChain.{u} (p := 1))).app _
      (moveEdge (π := FactorisationOperad.toFinPtd) (ω := spaceOperations k H X)
        (σ := stepsChain.{u} (p := 1)) (i := 0) (l := 0) (l' := 1) (j := 1) le_rfl
        (Fin.zero_le 1) le_rfl (0 : Fin 1) a ha).edge) := by
  refine isCoCartesianEdge_move_of_values hR hR' (isPullback_localChains k H X) hW
    (σ := stepsChain.{u} (p := 1)) (r := (0 : Fin 1)) F hF hu a ha ?_
  intro m n d x θ hx hθ hθp hd B v hv hvb
  subst hx
  refine hvalue d hd θ hθp hθ hv ?_
  have hc : chainsOf a =
      ComposableArrows.mk₀ (ClassicalPrestack.classicalPointAt v).1 := by
    rw [← hvb]
    exact (chains_fibrePoint hR hR' (isPullback_localChains k H X) hW _ v).trans
      (ComposableArrows.ext₀ rfl)
  have hYv : Y = (ClassicalPrestack.classicalPointAt v).1 :=
    congrArg (fun C : ComposableArrows _ 0 => C.obj 0) (hY.symm.trans hc)
  have key : ∀ {Z : RootedChainPoint.{u, u + 1} k H X} (_ : Y = Z)
      (e : stepsOperation.{u} 1 = Z.chain.operation), FirstStepExtends Z.chain e := by
    rintro _ rfl e
    exact hfirst e
  exact key hYv _

end LanglandsTheory.UnitAssociative

end
