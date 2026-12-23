import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalLift
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.HeckeSlices
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.CurveDescent
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepChains
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepExistence
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourPushes
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKept
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes

/-!
# Lifts with universal values for a reductive group

For a reductive group the pushes of colours and of the module along the transports of chains are
universally left adjointable.  So over every operator a half-twisted object of the sheaves on the
global spaces has an edge with universal values and a half-twisted end.

## Main results

* `LanglandsTheory.Hecke.exists_halfTwisted_universalGlobalEdge_of_reductive`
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
/-- **Lifts with universal values and half-twisted ends over every operator**, for a reductive
group. -/
theorem exists_halfTwisted_universalGlobalEdge_of_reductive
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (x : (globalHeckeSheaves χ hχ) _⦋0⦌)
    (hx : IsHalfTwistedOnCurve χ hχ x ∧
      IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x))
    (f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌)
    (hf : (nerve HeckeActionOperad.{u + 1}).δ 1 f = (globalProjection χ hχ).app _ x) :
    ∃ e, (globalHeckeSheaves χ hχ).δ 1 e = x ∧
      (IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) ∧
        IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _
          ((globalHeckeSheaves χ hχ).δ 0 e))) ∧
      (globalProjection χ hχ).app _ e = f ∧ IsUniversalGlobalEdge χ hχ e := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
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
  exact exists_halfTwisted_universalGlobalEdge χ hχ hG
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
    (isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG) x hx f hf

end LanglandsTheory.Hecke

end
