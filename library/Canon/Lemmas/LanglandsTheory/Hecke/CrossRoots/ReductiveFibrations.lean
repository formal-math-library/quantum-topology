import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.ChainFibration
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.LocalChainFibration
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Both left fibrations of chains with roots for a reductive group

For a connected reductive group in characteristic zero relative determinants of runs are lines, so
the chains with roots on discs and the chains of all outputs form left fibrations over operations
and algebras once relative determinants have images along maps of chains and composites compatible
with them.

## Main results

* `LanglandsTheory.leftFibrations_chains_of_laws`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The chains with roots on discs and those of all outputs form left fibrations** for a
connected reductive group, given images and composites of relative determinants of runs. -/
theorem leftFibrations_chains_of_laws (hH : HopfAlgebra.IsReductive k H)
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
          Q.IsRunComposite h' b₁ b₂ b₃) :
    SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)) ∧
      ∀ (L : StackLine (bunStack X (hopfGroup k H))) (χ : RatioFamily.{u, u + 1} L)
        (hχ : IsDetRatio χ), SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)) :=
  ⟨leftFibrations_rootedChainPoint_toBase (invertible_runDet_chainPoint hH) hpush hmul hcomp,
    fun _ χ hχ => leftFibrations_heckeChain_of_runs (invertible_runDet_chainPoint hH) hpush hmul
      hcomp χ hχ⟩

end LanglandsTheory
