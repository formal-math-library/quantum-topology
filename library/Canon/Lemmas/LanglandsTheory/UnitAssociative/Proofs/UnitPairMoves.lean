import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.PairCoCartesian
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.PairValue
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitImageValues

/-!
# The move of two steps over the unit of a Satake functor

The value of a Satake functor at the trivial representations has no values off the unit locus,
given injective triples, so its universal map of sheaves at two steps is invertible where the first
step is trivial.  So the move of two steps to their convolution is coCartesian there, over any
algebra.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.isInvertibleEdge_valueEdgeAt_unitImage`: the universal map;
* `LanglandsTheory.UnitAssociative.isCoCartesianEdge_pairMove_unitImage`: the move.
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
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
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
  (hH : HopfAlgebra.IsReductive k H) (hS : HasUnitValues P S)
  (htriples : HasInjectiveTriples P (unitImage S) (unitImage_proj hS.1))

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The value at two steps is half-twisted. -/
theorem isHalfTwisted_unitImage_steps
    (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})) :
    IsHalfTwisted ((unitImage S).app (op ⦋0⦌) (ComposableArrows.mk₀ (steps.{u + 1} 2))) :=
  (vertex_mem_fullSubcomplex_iff _).1 ((unitRepresentations X BG ≫ S).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (steps.{u + 1} 2))).2

include hH htriples in
/-- **The universal map of sheaves at two steps is invertible where the first step is trivial.** -/
theorem isInvertibleEdge_valueEdgeAt_unitImage :
    ∀ {m : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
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
              (isCorrespondenceSection_sectionAt (unitImage S) (unitImage_proj hS.1) _)))) m.1,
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
        (moduleFamily k).IsInvertibleEdge (valueEdgeAt hv d).edge :=
  fun d hd θ hθp hθ _ _ hv h => isInvertibleEdge_valueEdgeAt_of_firstStepExtends hR hR'
    (isPullback_localChains k H X) hW hH (unitImage S) (unitImage_proj hS.1)
    (hM := unitImage_app_fst hS) rfl (isQuasiIsoAt_inertMove hH hS.1)
    (isHalfTwisted_unitImage_steps S)
    (fun y hy n => forall_homologyVanishes_offUnit_of_hasUnitValues hS hH htriples y hy n)
    d hd θ hθp hθ hv h

include hR hR' hW hH hS htriples in
/-- **The move of two steps is coCartesian where the first is trivial.** -/
theorem isCoCartesianEdge_pairMove_unitImage
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (stepsChain.{u} (p := 1))).obj (stepsWhole (p := 1))))
    {Y : RootedChainPoint.{u, u + 1} k H X} (hY : chainsOf a = ComposableArrows.mk₀ Y)
    (hfirst : ∀ e : stepsOperation.{u} 1 = Y.chain.operation, FirstStepExtends Y.chain e) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((sectionAt (unitImage S) (unitImage_proj hS.1) (stepsChain.{u} (p := 1))).app _
        (moveEdge (π := FactorisationOperad.toFinPtd) (ω := spaceOperations k H X)
          (σ := stepsChain.{u} (p := 1)) (i := 0) (l := 0) (l' := 1) (j := 1) le_rfl
          (Fin.zero_le 1) le_rfl (0 : Fin 1) a ha).edge) :=
  isCoCartesianEdge_pairMove_of_values hR hR' hW (unitImage S) (unitImage_proj hS.1)
    (isUniversalValue_unitImage hH hS.1 _ _)
    (isInvertibleEdge_valueEdgeAt_unitImage hR hR' hW hH hS htriples)
    a ha hY hfirst

end LanglandsTheory.UnitAssociative

end
