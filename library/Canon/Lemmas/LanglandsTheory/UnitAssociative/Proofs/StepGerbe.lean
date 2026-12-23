import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.TwoStepGerbePoints
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepRuns

/-!
# The slice of two steps at the output is the gerbe of the first step

The runs of two steps and of their part at the output meet the hypotheses of the gerbe of the
first step, so the slice of chains with roots under a chain at the output has the crystals of the
gerbe of square roots of the line of the first step.

## Main results

* `LanglandsTheory.UnitAssociative.exists_hom_stepGerbe`
* `LanglandsTheory.UnitAssociative.isEquivalence_dmodPullback_stepGerbe`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory.Translations (stepsOperation)
open scoped TensorProduct

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (Hecke.chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (Hecke.chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (Hecke.chainBase k H X).obj b ⟶ (Hecke.chainBase k H X).obj c),
    (Hecke.chainBase k H X).map φ ≫ w = (Hecke.chainBase k H X).map g →
      ∃! χ : b ⟶ c, (Hecke.chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)
  (v : Hecke.RootedFibre k H X (Hecke.outputPart (stepsOperation.{u} 1)))

include hmul hcomp in
/-- **Every root of the first step is that of a point of the slice at the output.** -/
theorem exists_hom_stepGerbe
    {y : (sliceTotal (operationTransport (Hecke.chainBase k H X) hC hC'
      (Hecke.toOutputPart (stepsOperation.{u} 1))) (Hecke.forgetObj v)).obj}
    (R : Hecke.RootAt (Hecke.runLineOn hinv hpush hC hC'
      (Hecke.toOutputPart (stepsOperation.{u} 1)) (Hecke.forgetObj v) (stepRun 0)) y) :
    ∃ (w : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (Hecke.toOutputPart (stepsOperation.{u} 1))) v).obj)
      (φ : (R.point : (squareRootGerbe (Hecke.runLineOn hinv hpush hC hC'
          (Hecke.toOutputPart (stepsOperation.{u} 1)) (Hecke.forgetObj v) (stepRun 0))).obj) ⟶
        (Hecke.firstRootGerbe hinv hpush hR hR' hC hC'
          (Hecke.toOutputPart (stepsOperation.{u} 1)) v (stepRun 0)).obj w)
      (h : (squareRootGerbe (Hecke.runLineOn hinv hpush hC hC'
          (Hecke.toOutputPart (stepsOperation.{u} 1)) (Hecke.forgetObj v) (stepRun 0))).p.obj
            R.point =
        (squareRootGerbe (Hecke.runLineOn hinv hpush hC hC'
          (Hecke.toOutputPart (stepsOperation.{u} 1)) (Hecke.forgetObj v) (stepRun 0))).p.obj
          ((Hecke.firstRootGerbe hinv hpush hR hR' hC hC'
            (Hecke.toOutputPart (stepsOperation.{u} 1)) v (stepRun 0)).obj w)),
      (squareRootGerbe (Hecke.runLineOn hinv hpush hC hC'
        (Hecke.toOutputPart (stepsOperation.{u} 1)) (Hecke.forgetObj v) (stepRun 0))).p.map φ =
          eqToHom h :=
  Hecke.exists_hom_firstRootGerbe hinv @hpush hR @hR' hC @hC' hmul @hcomp _ isSplit_twoSteps
    eq_twoSteps (fun h => eq_of_isSplit_twoSteps h) isComap_bothSteps eq_outputRun v R

include hmul hcomp in
/-- **Crystals on the slice of two steps at the output are those on the gerbe of the first
step.** -/
theorem isEquivalence_dmodPullback_stepGerbe [CharZero k] :
    InfinityCat.IsEquivalence (dmodPullback (Hecke.firstRootGerbe hinv hpush hR hR' hC hC'
      (Hecke.toOutputPart (stepsOperation.{u} 1)) v (stepRun 0))) :=
  Hecke.isEquivalence_dmodPullback_firstRootGerbe hinv @hpush hR @hR' hC @hC' hmul @hcomp _
    isSplit_twoSteps eq_twoSteps (fun h => eq_of_isSplit_twoSteps h) isComap_bothSteps
    eq_outputRun v

end LanglandsTheory.UnitAssociative

end
