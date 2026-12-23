import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.InjectiveTriplesAt
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleFirstPairs
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleLastPairs

/-!
# The moves at three translations

For a reductive group the moves at a point of three translations read at a smaller algebra are
injective in the top degree once the products of two steps over translation sections there are:
slot injective for one section, jointly injective for two with one sum.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.moves_of_translations`: the two clauses.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat LanglandsSpectral
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation isHecke_outputPart isHecke_stepsOperation
  translationPoint translationChain translationHom translationsAt)
open LanglandsTheory.Hecke (outputPart RootedFibre forgetObj IsMapOver)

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

/-- **The first and last moves at three translations**, from the products of two steps. -/
theorem moves_of_translations (hH : HopfAlgebra.IsReductive k H)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (hone : ∀ b hb, MoveQuasiIso F hF (σ := joinFirstSteps.{u}) (1 : Fin 2) b hb)
    (hsel : ∀ a ha, FirstMoveQuasiIso F hF (σ := firstPairSteps.{u}) (0 : Fin 1) a ha)
    {R A : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme A ⟶ X} (φ : R ⟶ A)
    (hy : y = testHom φ ≫ x)
    (v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart.{u} 1)).disc fun _ => x) : Type u)ˣ)
    {l : Λ →+ ℤ} (hl₀ : l ≠ 0)
    (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
    (hw : forgetObj w = translationPoint P v (l + l + l))
    (hlift : ∀ (Z : RootedChainPoint.{u, u + 1} k H X)
      (hZ : Z.chain.operation = outputPart (stepsOperation.{u} 1)) (hA : A = Z.chain.algebra)
      (ν : (translationPoint P v (l + l + l)).1 ⟶ Z.chain), ν.operation = eqToHom hZ.symm →
      ν.map = φ ≫ eqToHom hA → ∃ φy : w.1 ⟶ Z,
        eqToHom (congrArg Subtype.val hw).symm ≫ (RootedChainPoint.Hom.chain φy :) = ν)
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hfirst : ∀ (C Z : RootedChainPoint.{u, u + 1} k H X) (n : C ⟶ Z)
      (c z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (hc : (spaceOperations k H X).app _ c = ComposableArrows.mk₀
        ((SubOperation.toOperation pairSteps).obj (partAtLevel FactorisationOperad.toFinPtd _
          (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (0 : Fin 1))))
      (wc : SSet.Edge c z), chainsOf c = ComposableArrows.mk₀ C →
      chainsOf z = ComposableArrows.mk₀ Z → chainsOf wc.edge = ComposableArrows.mk₁ n →
      algebrasOf c = algebraVertex S →
      algebrasOf wc.edge = (DGAlgebra k).σ 0 (algebraVertex S) →
      IsMapOver (RootedChainPoint.toBase k H X) (Hecke.toOutputPart (stepsOperation 1)) n →
      ∀ (hC : C.chain.operation = stepsOperation 1)
        (hZ : Z.chain.operation = Hecke.outputPart (stepsOperation 1))
        (hA : A = C.chain.algebra) (hA' : A = Z.chain.algebra)
        (ψ : (translationChain P v ![l, l]).1 ⟶ C.chain)
        (ν : (translationPoint P v (l + l)).1 ⟶ Z.chain),
      ψ.operation = eqToHom hC.symm → ψ.map = φ ≫ eqToHom hA → ν.operation = eqToHom hZ.symm →
      ν.map = φ ≫ eqToHom hA' →
      translationHom P v ![l, l] (c := l + l) (Fin.sum_univ_two _) ≫ ν =
        ψ ≫ RootedChainPoint.Hom.chain n →
      ∀ i, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map (sectionAt F hF pairSteps))) i fun _ => -(l P.twoRho))
    (hlast : ∀ {l' l'' : Fin 2 → (Λ →+ ℤ)} (h' : ∑ a, l' a = l + l + l)
      (h'' : ∑ a, l'' a = l + l + l), l' ≠ l'' →
      ∀ (b b' z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
        (wb wb' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌),
      algebrasOf z = algebraVertex S →
      algebrasOf wb = (DGAlgebra k).σ 0 (algebraVertex S) →
      algebrasOf wb' = (DGAlgebra k).σ 0 (algebraVertex S) →
      ∀ {Yb Yb' Yy : RootedChainPoint.{u, u + 1} k H X} (fb : Yb ⟶ Yy) (fb' : Yb' ⟶ Yy),
      chainsOf wb = ComposableArrows.mk₁ fb → chainsOf wb' = ComposableArrows.mk₁ fb' →
      ∀ (φy : w.1 ⟶ Yy) (φb : (translationChain P v l').1 ⟶ Yb.chain)
        (φb' : (translationChain P v l'').1 ⟶ Yb'.chain),
      translationHom P v l' h' ≫ eqToHom (congrArg Subtype.val hw).symm ≫
          (RootedChainPoint.Hom.chain φy :) = φb ≫ (RootedChainPoint.Hom.chain fb :) →
      translationHom P v l'' h'' ≫ eqToHom (congrArg Subtype.val hw).symm ≫
          (RootedChainPoint.Hom.chain φy :) = φb' ≫ (RootedChainPoint.Hom.chain fb' :) →
      RestrictedMovesJointlyInjective F hF pairSteps.{u + 1} (0 : Fin 1) b b' z wb wb'
        (-((l + l + l) P.twoRho)))
    (Q : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := 2)) stepsWhole)
    (Y : RootedChainPoint.{u, u + 1} k H X)
    (hY : Y.chain = translationsAt P (isHecke_stepsOperation 2) (imageUnit φ hy v) ![l, l, l])
    (hQ : chainsOf Q.val = ComposableArrows.mk₀ Y) (hQR : algebrasOf Q.val = algebraVertex S) :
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
        ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t') (-(l P.twoRho)) := by
  have hW := LanglandsSpectral.leftFibrations_localOperations hL
  refine ⟨fun i b₁ hb₁ g ρ₁ hρ₁ hρ₁β =>
      forall_isSlotInjective_move_leftSteps_space
        (invertible_runDet_chainPoint (X := X) hH)
        (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
        (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
        (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
          isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') F hF hW Q.val _ hone hsel
        (isSlotInjective_firstPairs_of_translations P F hF hW φ hy v l Q.val hQ hY _
          fun C Z n c z hc wc hcC hzZ hn hcR hwR =>
            hfirst C Z n c z hc wc hcC hzZ hn (hcR.trans hQR)
              (hwR.trans (congrArg _ hQR)))
        i b₁ hb₁ g ρ₁ hρ₁ hρ₁β,
    fun z ρz b b' ρ ρ' t t' ha₀ hz ha₀' hz' hT hT' _ =>
      smallMovesJointlyInjective_of_translations P F hF φ hy v hl₀ w hw hlift hlast Q.val hQR Y
        hQ hY z ρz b b' ρ ρ' t t' ha₀ hz ha₀' hz' hT hT'⟩

end LanglandsTheory.UnitAssociative

end
