import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourMorphisms
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# The squares at a changed colour for a reductive group

For a connected reductive group relative determinants of runs are lines with images along
morphisms and composites, so the square at a changed colour is a pullback of chains with roots as
soon as compatible objects over the parts glue.

## Main results

* `LanglandsTheory.Hecke.isObjectPullback_colour_reductive`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.HeckeActionOperad HopfAlgebra

namespace LanglandsTheory.Hecke

variable {a b z : HeckeActionOperad.{u + 1}} {h : a ⟶ b} {g : b ⟶ z}
  {d : Fin b.points.index.card} {c : Fin z.points.index.card}
  {e : (⟨a, z, h ≫ g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, z, g, c⟩}
  {f : (⟨a, z, h ≫ g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨a, b, h, d⟩}
  {e' : (⟨a, b, h, d⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩}
  {f' : (⟨b, z, g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩}
  {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The square at a changed colour is a pullback of chains with roots** for a connected
reductive group, when compatible objects over the parts glue. -/
theorem isObjectPullback_colour_reductive (hH : IsReductive k H)
    (hd : g.points.index d = some c)
    (hothers : ∀ d', g.points.index d' = some c → d' ≠ d → HeckeSteps.IsKeptColour h d')
    (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
    (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g)
    (hobj : ∀ {R : CommAlgCat.{u} k}, IsReduced R →
      ∀ {U Y V : RootedChainPoint.{u, u + 1} k H X} (ψu : U ⟶ V) (ψy : Y ⟶ V),
        (RootedChainPoint.toBase k H X).IsHomLift
          (Prod.mkHom (ColourOperation.toFactorisation.map e') (𝟙 R)) ψu →
        (RootedChainPoint.toBase k H X).IsHomLift
          (Prod.mkHom (ColourOperation.toFactorisation.map f') (𝟙 R)) ψy →
        ∃ (P : RootedChainPoint.{u, u + 1} k H X) (φu : P ⟶ U) (φy : P ⟶ Y),
          (RootedChainPoint.toBase k H X).IsHomLift
            (Prod.mkHom (ColourOperation.toFactorisation.map f) (𝟙 R)) φu ∧
          (RootedChainPoint.toBase k H X).IsHomLift
            (Prod.mkHom (ColourOperation.toFactorisation.map e) (𝟙 R)) φy ∧ φu ≫ ψu = φy ≫ ψy) :
    IsObjectPullback (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map e)
      (ColourOperation.toFactorisation.map f) (ColourOperation.toFactorisation.map e')
      (ColourOperation.toFactorisation.map f') :=
  isObjectPullback_colour_of_exists hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂'
    (fun A D => LanglandsSpectral.invertible_runDet_chainPoint hH A D)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P {_ _ _} h => RunMul.exists_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
    hobj

end LanglandsTheory.Hecke

end
