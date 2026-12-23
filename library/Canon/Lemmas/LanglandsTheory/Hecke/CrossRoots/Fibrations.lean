import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.ReductiveFibrations
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap

/-!
# Both left fibrations of chains with roots

For a connected reductive group on a smooth projective curve relative determinants of runs have
images and composites compatible with them, so the chains with roots on discs and the chains of
all outputs form left fibrations over operations and algebras.

## Main results

* `LanglandsTheory.leftFibrations_chains`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The chains with roots on discs and those of all outputs form left fibrations** for a
connected reductive group. -/
theorem leftFibrations_chains (hH : HopfAlgebra.IsReductive k H) :
    SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)) ∧
      ∀ (L : StackLine (bunStack X (hopfGroup k H))) (χ : RatioFamily.{u, u + 1} L)
        (hχ : IsDetRatio χ), SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)) :=
  leftFibrations_chains_of_laws hH (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P {_ _ _} h => RunMul.exists_runCompositeMap hH P h)
    fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h'

end LanglandsTheory

end
