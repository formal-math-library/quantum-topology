import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepShapes
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Points of three translations

A chain with roots on a translation chain of steps by one cocharacter, over the reduced algebra of
a field dg algebra, gives a point of the chains of steps over that dg algebra, whose steps are
points of the Grassmannian of the shape of the cocharacter at the label of the chain.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.exists_translationTriple`: the point and its steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Koszul ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsTheory.Translations (stepsOperation isHecke_outputPart translationChain)

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- **A chain of steps with roots over the reduced algebra is a point of the whole.** -/
theorem exists_stepsPoint {p : ℕ} (R : (DGAlgebra k) _⦋0⦌) (Y : RootedChainPoint.{u, u + 1} k H X)
    (hop : Y.chain.operation = stepsOperation p) (hY : Y.chain.algebra = reducedAlgebraOf R) :
    ∃ Q : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := p)) stepsWhole,
      chainsOf Q.val = ComposableArrows.mk₀ Y ∧ algebrasOf Q.val = R := by
  obtain ⟨z, hz, hzR, hzω⟩ := exists_spacePoint R Y hY
  have h : (spaceOperations k H X).app _ z = ComposableArrows.mk₀
      ((SubOperation.toOperation (stepsChain.{u} (p := p))).obj stepsWhole) :=
    hzω.trans (congrArg ComposableArrows.mk₀ hop)
  exact ⟨pointOf _ z h, (congrArg chainsOf (val_pointOf ..)).trans hz,
    (congrArg algebrasOf (val_pointOf ..)).trans hzR⟩

/-- **The point of three steps of one translation, with its steps.** -/
theorem exists_translationTriple (hH : HopfAlgebra.IsReductive k H)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    {p : ℕ} (R : (DGAlgebra k) _⦋0⦌) {A : CommAlgCat.{u} k} (hA : A = reducedAlgebraOf R)
    {x : testScheme A ⟶ X}
    {ϖ : discRing ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x) : Type u)ˣ}
    (hϖ : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x).tuple i =
        Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x).puncturedLabels).hom ϖ)
    (l : Fin (p + 1) → (Λ →+ ℤ)) (Y : RootedChainPoint.{u, u + 1} k H X)
    (hY : Y.chain = (translationChain P v l).1) :
    ∃ Q : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := p)) stepsWhole,
      chainsOf Q.val = ComposableArrows.mk₀ Y ∧ algebrasOf Q.val = R ∧
      ∀ i : Fin (p + 1), ∃ G : (grassmannianGerbe k H X 0).obj,
        ∃ h : G.obj.point.chain.algebra = A,
          G.obj.point.chain.algebra = reducedAlgebraOf R ∧ IsStep i Y G.obj.point ∧
            HasPositionShape G.obj P (l i) ∧
            ∀ a, G.obj.point.chain.points a = LanglandsStatement.testHom (eqToHom h.symm) ≫ x := by
  have halg : Y.chain.algebra = A := congrArg (fun C => C.algebra) hY
  have hop : Y.chain.operation = stepsOperation p := congrArg (fun C => C.operation) hY
  obtain ⟨Q, hQ, hQR⟩ := exists_stepsPoint R Y hop (halg.trans hA)
  refine ⟨Q, hQ, hQR, fun i => ?_⟩
  obtain ⟨G, hG, hGop, hGA⟩ := exists_isStep
    (exists_isHomLift_of_leftFibrations hL) (invertible_runDet_chainPoint (X := X) hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') i hop
  obtain ⟨G₀, hG₀, hshape, e, hpts⟩ := exists_grassmannianPoint_of_isStep hϖ hv l hY hG
  subst hG₀
  exact ⟨⟨G₀, Grassmannian.hasBaseChanges_point hH G₀⟩, e.symm, (hGA.trans halg).trans hA, hG,
    hshape, hpts⟩

end LanglandsTheory.UnitAssociative

end
