import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.InjectiveTriples
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationBaseChange

/-!
# Injective triples from coordinates over smaller algebras

A coordinate over an algebra that the label comes from gives one at the label, and the translation
chain there is the image of the one over the smaller algebra.  So injective triples follow once at
each label that is not rational the moves at such images are injective.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.isCoordinate_imageUnit`: images of coordinates are coordinates;
* `LanglandsTheory.UnitAssociative.hasInjectiveTriples_of_images`: the supply.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat LanglandsSpectral
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation isHecke_outputPart isHecke_stepsOperation
  translationChain translationsAt offUnit)

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

omit [IsAlgClosed k] [CharZero k] in
/-- **The image of a coordinate at the image of the point, read at any operation with one label, is
a coordinate.** -/
theorem isCoordinate_imageUnit {R A : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    {y : testScheme A ⟶ X} (φ : R ⟶ A) (hy : y = testHom φ ≫ x)
    {ρ₀ ρ : FactorisationOperation.{u + 1}} {h₀ : (colour ρ₀).isHecke = true}
    {hρ : (colour ρ).isHecke = true} [Subsingleton (Label ρ₀)] [Subsingleton (Label ρ)]
    {ϖ : discRing ((Translations.offNode h₀).disc fun _ => x).tuple}
    {w : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode h₀).disc fun _ => x) : Type u)ˣ}
    (hϖ : ∀ i, pointDiscIdeal ((Translations.offNode h₀).disc fun _ => x).tuple i = Ideal.span {ϖ})
    (hw : w.val = (toPuncturedAt ((Translations.offNode h₀).disc fun _ => x).tuple
      ((Translations.offNode h₀).disc fun _ => x).puncturedLabels).hom ϖ) :
    ∃ ϖ' : discRing ((Translations.offNode hρ).disc fun _ => y).tuple,
      (∀ i, pointDiscIdeal ((Translations.offNode hρ).disc fun _ => y).tuple i =
        Ideal.span {ϖ'}) ∧
      (offUnit hρ (imageUnit φ hy w)).val =
        (toPuncturedAt ((Translations.offNode hρ).disc fun _ => y).tuple
          ((Translations.offNode hρ).disc fun _ => y).puncturedLabels).hom ϖ' := by
  let d := Translations.offHom h₀ hρ φ hy
  refine ⟨(PuncturedDiscData.isSubtuple d).discMap.hom ϖ, fun i => ?_, ?_⟩
  · obtain ⟨p, hp, hpi⟩ := d.exists_eq i.1 i.2
    rw [← (PuncturedDiscData.isSubtuple d).map_pointDiscIdeal (i := ⟨p, hp⟩) (j := i) hpi, hϖ,
      Ideal.map_span, Set.image_singleton]
  · have e : Translations.offHom h₀ h₀ φ hy ≫
        Translations.offHom h₀ hρ (𝟙 A) (x := y) Translations.eq_testHom_id = d :=
      PuncturedDiscData.Hom.ext (Category.comp_id φ)
    have h₁ : (offUnit hρ (imageUnit φ hy w)).val =
        (PuncturedDiscData.functionsFunctor.map d).hom w.val := by
      rw [← e, CategoryTheory.Functor.map_comp]
      rfl
    refine h₁.trans ((congrArg (fun z => (PuncturedDiscData.functionsFunctor.map d).hom z)
      hw).trans ?_)
    exact congrArg (fun g => g.hom ϖ)
      (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple d).discMap
        (PuncturedDiscData.puncturedAt_le d))

variable (P : HopfAlgebra.BorelTorus k H Λ)
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

/-- **Injective triples from translation chains read at smaller algebras.** -/
theorem hasInjectiveTriples_of_images (hH : HopfAlgebra.IsReductive k H)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (h : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra S →
      ∀ (A : CommAlgCat.{u} k), A = reducedAlgebraOf (algebraVertex S) →
      ∀ (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L], (CommAlgCat.of k L ≅ A) →
      ∀ y : testScheme A ⟶ X,
        (∀ x₀, y ≠ LanglandsStatement.testHom (CommAlgCat.ofHom (Algebra.ofId k A)) ≫ x₀) →
      ∀ l : Λ →+ ℤ, P.IsDominant l → l ≠ 0 →
      ∃ (R : CommAlgCat.{u} k) (x : testScheme R ⟶ X) (φ : R ⟶ A) (hy : y = testHom φ ≫ x)
        (ϖ : discRing ((Translations.offNode (isHecke_outputPart.{u} 1)).disc fun _ => x).tuple)
        (w : (PuncturedDiscData.functionsFunctor.obj
          ((Translations.offNode (isHecke_outputPart.{u} 1)).disc fun _ => x) : Type u)ˣ),
        (∀ i, pointDiscIdeal
          ((Translations.offNode (isHecke_outputPart.{u} 1)).disc fun _ => x).tuple i =
            Ideal.span {ϖ}) ∧
        w.val = (toPuncturedAt
          ((Translations.offNode (isHecke_outputPart.{u} 1)).disc fun _ => x).tuple
          ((Translations.offNode (isHecke_outputPart.{u} 1)).disc fun _ => x).puncturedLabels).hom
            ϖ ∧
        ∀ (Q : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := 2)) stepsWhole)
          (Y : RootedChainPoint.{u, u + 1} k H X),
          Y.chain = translationsAt P (isHecke_stepsOperation 2) (imageUnit φ hy w) ![l, l, l] →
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
  refine hasInjectiveTriples_of_coordinates P F hF hH hL
    fun S hS A hA L _ _ _ ε y hne l hl hl₀ => ?_
  obtain ⟨R, x, φ, hy, ϖ, w, hϖ, hw, hmoves⟩ := h S hS A hA L ε y hne l hl hl₀
  obtain ⟨ϖ', hϖ', hw'⟩ := isCoordinate_imageUnit (hρ := isHecke_outputPart.{u} 2) φ hy hϖ hw
  refine ⟨ϖ', offUnit (isHecke_outputPart 2) (imageUnit φ hy w), hϖ', hw', fun Q Y hY hQ hQR =>
    hmoves Q Y (hY.trans ?_) hQ hQR⟩
  have e : Translations.stepsUnit (offUnit (isHecke_outputPart 2) (imageUnit φ hy w)) =
      offUnit (isHecke_stepsOperation 2) (imageUnit φ hy w) :=
    Translations.map_offUnit _ _ _ _
  have e' : (fun _ : Fin 3 => l) = ![l, l, l] := by
    funext a
    fin_cases a <;> rfl
  exact congrArg₂ (fun u' l' => Translations.loopsChain (isHecke_stepsOperation 2) y
    (Translations.cocharacterLoops P l' u')) e e'

end LanglandsTheory.UnitAssociative

end
