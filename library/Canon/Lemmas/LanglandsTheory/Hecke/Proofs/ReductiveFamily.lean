import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.HeckeSlices
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.CurveDescent
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepChains
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepExistence
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourPushes
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FamilyFromSquares
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptCorrespond
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.SquareKinds
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.Proofs.ReductiveModuleSquare
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.SegalLocal.Proofs.ColourPullback

/-!
# The automorphic family of a reductive group

For a reductive group the laws of relative determinants hold, so chains form left fibrations and
objects correspond at kept positions, slices of chains at Hecke outputs are universally left
adjointable and bundles glued below node extensions come from chains.  The squares at
changed positions are pullbacks of objects, as composites of runs are associative and symmetric.
So the automorphic family is a coCartesian fibration.

## Main results

* `LanglandsTheory.Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite Limits ClassicalLanglands DerivedGeometry SSet InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsStatement.HeckeActionOperad
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH in
/-- **The automorphic family of a reductive group is a coCartesian fibration.** -/
theorem isCoCartesianFibration_globalAutomorphicFamily_of_reductive :
    IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ) := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hW : SSet.leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)) :=
    (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _) :
      lift (globalAutomorphicPoints.toOperation χ hχ) (globalAutomorphicPoints.toAlgebras χ hχ) =
        (globalAutomorphicPoints χ hχ).hom) ▸ MorphismProperty.of_isPullback
          (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _).flip (hG L χ hχ)
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hinv := invertible_runDet_chainPoint (X := X) hH
  have hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
        Submodule.span B.algebra (Set.range p) = ⊤ ∧
          ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x :=
    fun {_ _} f {_ _} h => exists_runPushMap hH f h
  have hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → A.IsRunComposite h a₁ a₂ a₃ →
          B.IsRunComposite h' b₁ b₂ b₃ :=
    fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h'
  have hsurj := fun {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'} (ho : IsNodeExtension o)
      {N : GlobalNode ρ'} (hN : IsLeastOverStart o N)
      (v : (curveFibre X (hopfGroup k H) ρ').obj) A hA M =>
    exists_stepModification_of_chains (v := v) hN.inputs_eq_empty hN.start_le
      (fun b _ S s => exists_chain_over_node ho hN b S s) A hA M
  exact isCoCartesianFibration_globalAutomorphicFamily_of_squares χ hχ (hG L χ hχ) hW
    (fun h c f e₁ e₂ => isUniversallyLeftAdjointable_colourPush χ hχ _ _
      (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL)
      (fun ρ => isUniversallyLeftAdjointable_toOutputPart hH hpush
        (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h) hcomp
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ρ)
      h c f e₁ e₂)
    (fun h f e₁ e₂ => isUniversallyLeftAdjointable_modulePush χ hχ _ _
      (fun ρ a ha => exists_descended_curveFibre hH hsurj ρ a ha)
      (fun h o e₁ e₂ => isUniversallyLeftAdjointable_curvePush_of_modifications hH hsurj h o e₁ e₂)
      h f e₁ e₂)
    (fun h r hr f => objectsCorrespond_kept χ hχ
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) hinv hpush
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h) hcomp _ h r hr f)
    (fun h g r hr f => objectsCorrespond_below χ hχ
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) hinv hpush
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h) hcomp _ h r hr f)
    (fun h g d r hd hk hothers e f e' f' he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂' =>
      isObjectPullback_changedPosition χ hχ
        (fun h g d c hd _ hothers e f e' f' he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂' =>
          isObjectPullback_colour_of_swap hH hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂'
            fun P {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap P hH h h')
        (fun h g d hd hk hothers e f e' f' =>
          isObjectPullback_module_of_reductive hH χ hχ h g d hd hk hothers e f e' f')
        h g d r hd hk hothers
        e f e' f' he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂')

end LanglandsTheory.Hecke

end
