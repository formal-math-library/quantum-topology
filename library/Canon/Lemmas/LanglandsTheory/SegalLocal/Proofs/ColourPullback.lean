import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourPullbackOfChains
import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourChain
import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative

/-!
# The squares at a changed colour are pullbacks

For a connected reductive group compatible chains over the parts at a changed colour glue, so the
square there is a pullback of chains with roots, composites of runs being symmetric.

## Main results

* `LanglandsTheory.Hecke.isObjectPullback_colour_of_swap`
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
reductive group, composites of runs being symmetric. -/
theorem isObjectPullback_colour_of_swap (hH : IsReductive k H)
    (hd : g.points.index d = some c)
    (hothers : ∀ d', g.points.index d' = some c → d' ≠ d → HeckeSteps.IsKeptColour h d')
    (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
    (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g)
    (hswap : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ a₂ a₃},
      P.IsRunComposite h a₁ a₂ a₃ → P.IsRunComposite h' a₂ a₁ a₃) :
    IsObjectPullback (RootedChainPoint.toBase k H X) (ColourOperation.toFactorisation.map e)
      (ColourOperation.toFactorisation.map f) (ColourOperation.toFactorisation.map e')
      (ColourOperation.toFactorisation.map f') :=
  have : Algebra.FinitePresentation k H :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  isObjectPullback_colour_of_chains hH hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂'
    (fun P {_ _ _ _ _ _} h₁₂ h h₂₃ h' {_ _ _ _ _ _} =>
      RunMul.isRunComposite_assoc hH P h₁₂ h h₂₃ h')
    hswap fun pu py eU eY eV hpu hpy _ _ =>
      exists_chain_colour (φ := h.points) (γ := g.points) hd
        (fun b hb hbd x x' hx hx' _ _ => by
          obtain ⟨x₀, hx₀, -⟩ := hothers b hb hbd
          exact ((hx₀ x).1 hx).trans ((hx₀ x').1 hx').symm)
        ⟨congrArg (fun m => m.points) he₁, congrArg (fun m => m.points) he₂⟩
        ⟨congrArg (fun m => m.points) hf₁, congrArg (fun m => m.points) hf₂⟩
        ⟨congrArg (fun m => m.points) he₁', congrArg (fun m => m.points) he₂'⟩
        ⟨congrArg (fun m => m.points) hf₁', congrArg (fun m => m.points) hf₂'⟩
        pu py eU eY eV hpu hpy

end LanglandsTheory.Hecke

end
