import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourObjects
import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourReductive
import Canon.Lemmas.LanglandsTheory.SegalLocal.SquareRoots

/-!
# The squares at a changed colour from glued chains

For a connected reductive group the square at a changed colour is a pullback of chains with roots
once compatible chains over the parts glue, composites of runs being associative and symmetric.

## Main results

* `LanglandsTheory.Hecke.isObjectPullback_colour_of_chains`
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
reductive group, when compatible chains over the parts glue and composites of runs associate and
commute. -/
theorem isObjectPullback_colour_of_chains (hH : IsReductive k H)
    (hd : g.points.index d = some c)
    (hothers : ∀ d', g.points.index d' = some c → d' ≠ d → HeckeSteps.IsKeptColour h d')
    (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
    (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g)
    (hassoc : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
      {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
      (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
      (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
      P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
        P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)
    (hswap : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ a₂ a₃},
      P.IsRunComposite h a₁ a₂ a₃ → P.IsRunComposite h' a₂ a₁ a₃)
    (hchain : ∀ {U Y V : ChainPoint.{u, u + 1} X (hopfGroup k H)} (pu : U ⟶ V) (py : Y ⟶ V)
      (eU : U.operation = ColourOperation.toFactorisation.obj ⟨a, b, h, d⟩)
      (eY : Y.operation = ColourOperation.toFactorisation.obj ⟨b, z, g, c⟩)
      (eV : V.operation = ColourOperation.toFactorisation.obj ⟨b, b, 𝟙 b, d⟩),
      ChainPoint.Hom.operation pu =
          eqToHom eU ≫ ColourOperation.toFactorisation.map e' ≫ eqToHom eV.symm →
      ChainPoint.Hom.operation py =
          eqToHom eY ≫ ColourOperation.toFactorisation.map f' ≫ eqToHom eV.symm →
      IsIso (ChainPoint.Hom.map pu) → IsIso (ChainPoint.Hom.map py) →
      ∃ (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
        (eP : P.operation = ColourOperation.toFactorisation.obj ⟨a, z, h ≫ g, c⟩) (cu : P ⟶ U)
        (cv : P ⟶ Y),
        ChainPoint.Hom.operation cu =
            eqToHom eP ≫ ColourOperation.toFactorisation.map f ≫ eqToHom eU.symm ∧
          ChainPoint.Hom.operation cv =
            eqToHom eP ≫ ColourOperation.toFactorisation.map e ≫ eqToHom eY.symm ∧
          (∃ e : P.algebra = Y.algebra, ChainPoint.Hom.map cv = eqToHom e) ∧ cu ≫ pu = cv ≫ py) :
    IsObjectPullback (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map e)
      (ColourOperation.toFactorisation.map f) (ColourOperation.toFactorisation.map e')
      (ColourOperation.toFactorisation.map f') :=
  isObjectPullback_colour_reductive hH hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂'
    fun {_} _ {_ _ _} ψu ψy hu hy => exists_obj_of_chain_of_roots hchain
      (exists_roots_of_square (fun A D => LanglandsSpectral.invertible_runDet_chainPoint hH A D)
        (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
        (fun P {_ _ _} h => RunMul.exists_bijective_runCompositeMap hH P h)
        (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
          isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
        hassoc hswap
        (isGluingSquare_changedColour hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂')
        (subsingleton_comap_changedColour hf₁'))
      ψu ψy hu hy

end LanglandsTheory.Hecke

end
