import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Factor
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Lift
import Canon.Lemmas.LanglandsSpectral.HK.HeckeChainFibration
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.ColourChainFibration

/-!
# The chains of all outputs form a left fibration

For a smooth projective curve the chains with roots of all three kinds of outputs form a left
fibration over operations and algebras as soon as the relative determinants of runs are
invertible, have images along maps of chains and compose compatibly with them.

## Main results

* `LanglandsTheory.leftFibrations_heckeChain_of_runs`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}

/-- **The chains of all outputs form a left fibration over operations and algebras**, given the
laws of relative determinants of runs. -/
theorem leftFibrations_heckeChain_of_runs
    (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
          Q.IsRunComposite h' b₁ b₂ b₃)
    (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
    SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)) :=
  leftFibrations_heckeChain_toBase χ hχ
    (fun B _ _ f => rootedColourChain_exists_lift hinv hpush hmul hcomp B f)
    (fun φ g w h => rootedColourChain_existsUnique_factor hpush φ g w h)
    (fun A _ _ f => rootedCrossChain_exists_lift hinv hmul hχ A f)
    (fun x y w h => rootedCrossChain_existsUnique_factor hpush hχ x y w h)

end LanglandsTheory
