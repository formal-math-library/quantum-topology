import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.GenericTranslation
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepLeafSigns
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationCore
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleStepMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitImageValues

/-!
# Injective triples for the image of the trivial representations

A label that is not rational comes from a point over a curve, where the translation points of twice
and three times a cocharacter have roots.  The products of two steps are injective in the top
degree over translation sections there, so the moves at three translations of the label are.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.hasInjectiveTriples_unitImage`: for a map that keeps values;
* `LanglandsTheory.UnitAssociative.hasInjectiveTriples_of_hasUnitValues`: for a Satake functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat LanglandsSpectral
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation isHecke_outputPart translationPoint
  translationChain translationHom)
open LanglandsTheory.Hecke (outputPart RootedFibre forgetObj IsMapOver)

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

variable [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) (hH : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hH in
/-- **Injective triples** for the image of the trivial representations, when its value at one
point is perverse and is the delta crystal at the unit over rational points. -/
theorem hasInjectiveTriples_unitImage
    {hM : ((unitImage S).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))).1 =
        ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    (hperverse : IsShiftedPerverse ((unitImage S).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))) hM)
    (hdelta : ∀ x, IsDeltaAtUnit P ((unitImage S).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))) hM x) :
    HasInjectiveTriples P (unitImage S) (unitImage_proj hS) := by
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  have hL := (leftFibrations_chains (X := X) hH).1
  refine hasInjectiveTriples_of_images P _ _ hH hL fun S₀ hS₀ A hA L _ _ _ ε y hne l hl hl₀ => ?_
  have eA := CommAlgCat.algEquivOfIso ε
  have hAf : IsField A := (eA : L ≃+* A).symm.toMulEquiv.isField (Field.toIsField L)
  have hl₂ : P.IsDominant (l + l) := fun α hα => add_nonneg (hl α hα) (hl α hα)
  have hl₃ : P.IsDominant (l + l + l) := fun α hα => add_nonneg (hl₂ α hα) (hl α hα)
  obtain ⟨R, x, ϖ, v, φ, w, hw, hR, hft, hdim, -, hy, hgen, hv, -, hlift⟩ :=
    exists_genericTranslation P hH hAf hne 1 ![l + l, l + l + l]
  have hu := isUniversalValue_unitImage hH hS pairSteps.{u + 1} (0 : Fin 1)
  have hinert := isQuasiIsoAt_inertMove (p := 1) hH hS
  have hhalf := (vertex_mem_fullSubcomplex_iff _).1 ((unitRepresentations X BG ≫ S).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (steps.{u + 1} 2))).2
  have hlift' : ∀ (i : Fin 2) (Z : RootedChainPoint.{u, u + 1} k H X), A = Z.chain.algebra →
      ∀ f : (translationPoint P v (![l + l, l + l + l] i)).1 ⟶ Z.chain,
        ∃ φy : (w i).1 ⟶ Z, eqToHom (congrArg Subtype.val (hw i)).symm ≫
          (RootedChainPoint.Hom.chain φy :) = f := fun i Z hZ f => by
    subst hZ
    let _ : Field Z.chain.algebra := hAf.toField
    refine hlift i Z (fun c _ => ?_) f
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (eA.symm c)
    exact ⟨eA d, by rw [← map_mul, ← hd, AlgEquiv.apply_symm_apply]⟩
  refine ⟨R, x, φ, hy, ϖ, v, hgen, hv,
    moves_of_translations P _ _ hH hL (moveQuasiIso_joinFirstSteps hH hS)
      (firstMoveQuasiIso_firstPairSteps hH hS
        (LanglandsSpectral.leftFibrations_localOperations hL)) φ hy v hl₀ (w 1) (hw 1)
      (fun Z _ hA' f _ _ => hlift' 1 Z hA' f)
      (fun C Z n c z hc wc hcC _ hn _ hwR hn' _ _ _ hAZ ψ ν _ _ _ _ hcomp => ?_)
      (fun {l' l''} h' h'' hl' => ?_)⟩
  · obtain ⟨φz, hφz⟩ := hlift' 0 Z hAZ ν
    intro i
    refine isSlotInjective_move_of_translation P _ _ hH rfl hperverse hdelta hL hinert hu
      hhalf hdim hgen hv hl₂ (l := ![l, l]) (Fin.sum_univ_two _) (w 0)
      (hw 0) hS₀ c z hc wc hwR n hn hn' φz ψ
      ((congrArg (translationHom P v ![l, l] (Fin.sum_univ_two _) ≫ ·) hφz).trans hcomp) i
      (fun _ => -(l P.twoRho)) ?_
    rw [AddMonoidHom.add_apply, Finset.sum_const, neg_add]
    rw [show (Finset.univ : Finset _).card = 2 from ?_, two_smul]
    exact (Finset.card_fin _).trans ((card_section_point
      (isCorrespondenceSection_sectionAt (unitImage S) (unitImage_proj hS) pairSteps.{u + 1})
        _).symm.trans card_leaves_pairSteps)
  · intro b b' z wb wb' hz hwb hwb' Yb Yb' Yy fb fb' hfb hfb' φy φb φb' e e'
    exact restrictedMovesJointlyInjective_of_translation P _ _ hH rfl hperverse hdelta hL hinert
      hu hhalf hdim hgen hv hl₃ h' h'' hl' (w 1) (hw 1) hS₀ b b' z wb wb'
      hwb hwb' fb fb' hfb hfb' φy φb φb' e e'

/-- **A Satake functor has injective triples** at the trivial representations. -/
theorem hasInjectiveTriples_of_hasUnitValues
    {P : HopfAlgebra.BorelTorus k H Λ}
    (hS : HasUnitValues P S) (hH : HopfAlgebra.IsReductive k H) :
    HasInjectiveTriples P (unitImage S) (unitImage_proj hS.1) :=
  hasInjectiveTriples_unitImage P hH hS.1 (hS.isPerverse (unitImage_app_fst hS)) (hS.isDelta _)

end LanglandsTheory.UnitAssociative

end
