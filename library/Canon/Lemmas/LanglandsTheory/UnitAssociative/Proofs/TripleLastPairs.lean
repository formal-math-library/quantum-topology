import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.BracketingOperations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationBaseChange
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleLastMoves

/-!
# The last moves at three translations

At the point of a translation chain by `l, l, l` whose label and unit come from a smaller algebra,
the two restrictions to the second operators receive the translation chains by `2 l, l` and by
`l, 2 l` over the smaller algebra, over one morphism at the output.  So the last moves are jointly
injective once two translation sections of different cocharacters with one sum are so.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.smallMovesJointlyInjective_of_translations`: the last moves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement
  CommDGAlgCat
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation isHecke_outputPart
  translationPoint translationChain translationHom translationsAt)
open LanglandsTheory.Hecke (outputPart RootedFibre forgetObj IsMapOver)

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- A morphism over a map of operations and a constant algebra lies over that map. -/
theorem isMapOver_of_mk₁ [IsProper X.hom] {A B : RootedChainPoint.{u, u + 1} k H X} (f : A ⟶ B)
    (e : A.chain.algebra = B.chain.algebra) (hf : (RootedChainPoint.Hom.chain f).map = eqToHom e)
    {ρ σ : FactorisationOperation.{u + 1}} (g : ρ ⟶ σ)
    (ho : ComposableArrows.mk₁ (RootedChainPoint.Hom.chain f).operation =
      ComposableArrows.mk₁ g) :
    IsMapOver (RootedChainPoint.toBase k H X) g f :=
  ⟨congrArg (fun c : ComposableArrows _ 1 => c.obj 0) ho,
    congrArg (fun c : ComposableArrows _ 1 => c.obj 1) ho, e,
    Prod.ext (Functor.congr_hom ho (homOfLE (Fin.zero_le (1 : Fin 2)))) hf⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {R A : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme A ⟶ X} (φ : R ⟶ A)
  (hy : y = testHom φ ≫ x)
  (v : (PuncturedDiscData.functionsFunctor.obj
    ((Translations.offNode (isHecke_outputPart.{u} 1)).disc fun _ => x) : Type u)ˣ)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The last moves at three translations are jointly injective**, from the products of two steps
over two translation sections with one sum, when the translation point over the smaller algebra
lifts with roots. -/
theorem smallMovesJointlyInjective_of_translations {l : Λ →+ ℤ} (hl₀ : l ≠ 0)
    (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
    (hw : forgetObj w = translationPoint P v (l + l + l))
    (hlift : ∀ (Z : RootedChainPoint.{u, u + 1} k H X)
      (hZ : Z.chain.operation = outputPart (stepsOperation.{u} 1)) (hA : A = Z.chain.algebra)
      (ν : (translationPoint P v (l + l + l)).1 ⟶ Z.chain), ν.operation = eqToHom hZ.symm →
      ν.map = φ ≫ eqToHom hA → ∃ φy : w.1 ⟶ Z,
        eqToHom (congrArg Subtype.val hw).symm ≫ (RootedChainPoint.Hom.chain φy :) = ν)
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hcore : ∀ {l' l'' : Fin 2 → (Λ →+ ℤ)} (h' : ∑ a, l' a = l + l + l)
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
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : algebrasOf a = algebraVertex S)
    (Y : RootedChainPoint.{u, u + 1} k H X) (hYa : chainsOf a = ComposableArrows.mk₀ Y)
    (hY : Y.chain = translationsAt P (isHecke_stepsOperation 2) (imageUnit φ hy v) ![l, l, l])
    (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) (ρz : SSet.Edge a z)
    (b b' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ρ : SSet.Edge a b) (ρ' : SSet.Edge a b')
    (t t' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌) (ha₀ hz ha₀' hz')
    (hT : IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
      leftSteps (0 : Fin 1) a b z ρ ρz t)
    (hT' : IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
      rightSteps (0 : Fin 1) a b' z ρ' ρz t') :
    SmallMovesJointlyInjective (σ := leftSteps) F hF (σ' := rightSteps) (0 : Fin 1) (0 : Fin 1)
      a z ha₀ hz ha₀' hz' b hT.operation_b ρ
      ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) b' hT'.operation_b ρ'
      ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t') (-(l P.twoRho)) := by
  refine smallMovesJointlyInjective_of_chains F hF a Y hYa _ ?_ z ρz b b' ρ ρ' t t' ha₀ hz ha₀'
    hz' hT hT'
  intro B B' Z f g f' g' eB eZ eB' eZ' hc hf hg hf' hg' of og of' og' b b' z wb wb' _ _ _ _ _ hzR
    hwb hwb' hwR hwR'
  have hfm := isMapOver_of_mk₁ f eB hf _ (of.trans mk₁_dropFirst_leftSteps.{u})
  have hgm := isMapOver_of_mk₁ g eZ hg _ (og.trans mk₁_toLast_leftSteps.{u})
  have hfm' := isMapOver_of_mk₁ f' eB' hf' _ (of'.trans mk₁_dropFirst_rightSteps.{u})
  have hgm' := isMapOver_of_mk₁ g' eZ' hg' _ (og'.trans mk₁_toLast_rightSteps.{u})
  obtain ⟨hZ, hA, ν, hνo, hνm, key⟩ := exists_translationRestrictions.{u, u} (p := 2) P φ hy v
    (c := l + l + l) (l := ![l, l, l]) (by simp [Fin.sum_univ_three]) hY (f ≫ g)
    (IsMapOver.congr (regroup_toOutputPart.{u} joinFirst surjective_joinFirst) (hfm.comp hgm))
  obtain ⟨φy, hφy⟩ := hlift Z hZ hA ν hνo hνm
  obtain ⟨-, -, ψ, -, -, hψ⟩ := key joinFirst surjective_joinFirst B f g hfm hgm rfl _
    (partCocharacters_joinFirst l) (by simp [Fin.sum_univ_two])
  obtain ⟨-, -, ψ', -, -, hψ'⟩ := key joinLast surjective_joinLast B' f' g' hfm' hgm' hc.symm _
    (partCocharacters_joinLast l) (by simp [Fin.sum_univ_two, add_assoc])
  have hne : (![l + l, l] : Fin 2 → (Λ →+ ℤ)) ≠ ![l, l + l] := fun h =>
    hl₀ (by simpa using congrFun h 0)
  have e3 : 3 * -(l P.twoRho) = -((l + l + l) P.twoRho) := by
    simp only [AddMonoidHom.add_apply]
    ring
  rw [e3]
  exact hcore _ _ hne b b' z wb.edge wb'.edge (hzR.trans ha) (hwR.trans (congrArg _ ha))
    (hwR'.trans (congrArg _ ha)) g g' hwb hwb' φy ψ ψ'
    ((congrArg (translationHom P v _ _ ≫ ·) hφy).trans hψ)
    ((congrArg (translationHom P v _ _ ≫ ·) hφy).trans hψ')

end LanglandsTheory.UnitAssociative

end
