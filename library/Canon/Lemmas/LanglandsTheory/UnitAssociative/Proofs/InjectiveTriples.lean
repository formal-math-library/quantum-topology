import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldRoots
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TopVanishing
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationTriple

/-!
# Injective triples from translations

Triples of steps of the shape of `l` at a label exist: the translation chains by `l, l, l` at a
coordinate there, with roots.  So the supply `HasInjectiveTriples` follows once at each label that
is not rational some coordinate makes the moves at these chains injective in the top degree.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.hasInjectiveTriples_of_coordinates`: the supply.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat LanglandsSpectral
open LanglandsTheory.Translations (stepsOperation isHecke_outputPart translationChain)

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- The reduced algebra of a field algebra is the algebra of the classical point below. -/
theorem algebra_classicalPointAt_eq {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex S) :
    (ClassicalPrestack.classicalPointAt y).obj.point.chain.algebra =
      reducedAlgebraOf (algebraVertex S) :=
  (ClassicalPrestack.obj_classicalPointAt hy).trans rfl

/-- **Injective triples from translation chains at coordinates.** -/
theorem hasInjectiveTriples_of_coordinates (hH : HopfAlgebra.IsReductive k H)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (h : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra S →
      ∀ (A : CommAlgCat.{u} k), A = reducedAlgebraOf (algebraVertex S) →
      ∀ (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L], (CommAlgCat.of k L ≅ A) →
      ∀ x : testScheme A ⟶ X,
        (∀ x₀, x ≠ LanglandsStatement.testHom (CommAlgCat.ofHom (Algebra.ofId k A)) ≫ x₀) →
      ∀ l : Λ →+ ℤ, P.IsDominant l → l ≠ 0 →
      ∃ (ϖ : discRing ((Translations.offNode (isHecke_outputPart.{u} 2)).disc fun _ => x).tuple)
        (v : (PuncturedDiscData.functionsFunctor.obj
          ((Translations.offNode (isHecke_outputPart.{u} 2)).disc fun _ => x) : Type u)ˣ),
        (∀ i, pointDiscIdeal
          ((Translations.offNode (isHecke_outputPart.{u} 2)).disc fun _ => x).tuple i =
            Ideal.span {ϖ}) ∧
        v.val = (toPuncturedAt
          ((Translations.offNode (isHecke_outputPart.{u} 2)).disc fun _ => x).tuple
          ((Translations.offNode (isHecke_outputPart.{u} 2)).disc fun _ => x).puncturedLabels).hom
            ϖ ∧
        ∀ (Q : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := 2)) stepsWhole)
          (Y : RootedChainPoint.{u, u + 1} k H X),
          Y.chain = (translationChain P v fun _ => l).1 →
          chainsOf Q.val = ComposableArrows.mk₀ Y → algebrasOf Q.val = algebraVertex S →
          (∀ (i : Fin 2) (b₁ : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
            (hb₁ : (spaceOperations k H X).app _ b₁ = ComposableArrows.mk₀
              ((SubOperation.toOperation leftSteps).obj (partAtLevel _ leftSteps (i := 0) (l := 0)
                (j := 1) le_rfl (Fin.zero_le _) i)))
            (g : partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
                (0 : Fin 1) ⟶
              partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)
            (ρ₁ : SSet.Edge Q.val b₁), (spaceOperations k H X).app _ ρ₁.edge =
              ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps).map g) →
            (spaceAlgebras k H X).app _ ρ₁.edge =
              (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ Q.val) → ∀ z,
            IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) i b₁
              hb₁).map (sectionAt F hF leftSteps))) z fun _ => -(l P.twoRho)) ∧
          ∀ (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
            (ρz : SSet.Edge Q.val z)
            (b b' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
            (ρ : SSet.Edge Q.val b) (ρ' : SSet.Edge Q.val b')
            (t t' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌) (ha₀ hz ha₀' hz')
            (hT : IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
              leftSteps (0 : Fin 1) Q.val b z ρ ρz t)
            (hT' : IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
              rightSteps (0 : Fin 1) Q.val b' z ρ' ρz t'),
            (spaceAlgebras k H X).app _ ρz.edge =
              (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ Q.val) →
            SmallMovesJointlyInjective (σ := leftSteps) F hF (σ' := rightSteps) (0 : Fin 1)
              (0 : Fin 1) Q.val z ha₀ hz ha₀' hz' b hT.operation_b ρ
              ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) b' hT'.operation_b ρ'
              ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t') (-(l P.twoRho))) :
    HasInjectiveTriples P F hF := by
  intro S hS y hy L _ _ _ ε l hl hl₀ hs hnr
  let c := ClassicalPrestack.classicalPointAt y
  let x := c.obj.point.chain.points 0
  have := subsingleton_label c.obj
  have hA : c.obj.point.chain.algebra = reducedAlgebraOf (algebraVertex S) :=
    algebra_classicalPointAt_eq hy
  obtain ⟨ϖ, v, hϖ, hv, hmoves⟩ := h S hS c.obj.point.chain.algebra hA L ε x
    (fun x₀ hx => hnr x₀ fun j => (congrArg c.obj.point.chain.points
      (Subsingleton.elim j 0)).trans hx) l hl hl₀
  have hfield : IsField c.obj.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso ε).symm.toMulEquiv.isField (Field.toIsField L)
  obtain ⟨Y, hY⟩ := exists_rootedChainPoint_of_ordered hH (translationChain P v fun _ => l).1 hfield
    fun a b hab => (lt_or_gt_of_ne hab).imp Translations.precedes_stepsOperation
      Translations.precedes_stepsOperation
  obtain ⟨Q, hQ, hQR, hsteps⟩ := exists_translationTriple hH hL (algebraVertex S) hA hϖ hv
    (fun _ => l) Y hY
  obtain ⟨H₁, H₂⟩ := hmoves Q Y hY hQ hQR
  exact ⟨Q, Y, hQ, hQR, fun i => by
    obtain ⟨G, hG, hGR, hstep, hshape, hlabel⟩ := hsteps i
    exact ⟨G, hG, hGR, hstep, hshape, fun a b => (hlabel a).trans
      (congrArg (fun j => _ ≫ c.obj.point.chain.points j) (Subsingleton.elim 0 b))⟩, H₁, H₂⟩

end LanglandsTheory.UnitAssociative

end
