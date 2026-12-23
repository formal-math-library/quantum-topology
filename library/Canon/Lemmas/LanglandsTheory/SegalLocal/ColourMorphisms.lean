import Canon.Lemmas.LanglandsTheory.SegalLocal.SquareHom
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.SquareFunctor
import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps
import Canon.LanglandsStatement.CrossNode

/-!
# Morphisms glue along the squares at a changed colour

At a colour that is changed while the others over one colour of the output are kept, the images of
the four parts in the factorisation operad form a square along which chains with roots glue, so
compatible morphisms into the parts glue uniquely; the square is a pullback of objects as soon as
compatible objects over the parts glue.

## Main results

* `LanglandsTheory.Hecke.isGluingSquare_changedColour`
* `LanglandsTheory.Hecke.isObjectPullback_colour_of_exists`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.HeckeActionOperad
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {a b z : HeckeActionOperad.{u + 1}} {h : a ⟶ b} {g : b ⟶ z}
  {d : Fin b.points.index.card} {c : Fin z.points.index.card}
  {e : (⟨a, z, h ≫ g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, z, g, c⟩}
  {f : (⟨a, z, h ≫ g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨a, b, h, d⟩}
  {e' : (⟨a, b, h, d⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩}
  {f' : (⟨b, z, g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩}
  (hd : g.points.index d = some c)
  (hothers : ∀ d', g.points.index d' = some c → d' ≠ d → HeckeSteps.IsKeptColour h d')
  (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
  (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g)

include hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂' in
/-- The four parts at a changed colour form a square along which chains glue. -/
theorem isGluingSquare_changedColour :
    IsGluingSquare (ColourOperation.toFactorisation.map f) (ColourOperation.toFactorisation.map e)
      (ColourOperation.toFactorisation.map e') (ColourOperation.toFactorisation.map f') :=
  isGluingSquare_colour (φ := h.points) (γ := g.points) hd
    (fun b hb hbd x x' hx hx' _ _ => by
      obtain ⟨x₀, hx₀, -⟩ := hothers b hb hbd
      exact ((hx₀ x).1 hx).trans ((hx₀ x').1 hx').symm)
    ⟨congrArg (fun m => m.points) he₁, congrArg (fun m => m.points) he₂⟩
    ⟨congrArg (fun m => m.points) hf₁, congrArg (fun m => m.points) hf₂⟩
    ⟨congrArg (fun m => m.points) he₁', congrArg (fun m => m.points) he₂'⟩
    ⟨congrArg (fun m => m.points) hf₁', congrArg (fun m => m.points) hf₂'⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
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

include hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂' hinv hpush hmul hcomp in
/-- **The square at a changed colour is a pullback of chains with roots when compatible objects
over the parts glue**: morphisms glue uniquely. -/
theorem isObjectPullback_colour_of_exists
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
      (ColourOperation.toFactorisation.map f') where
  exists_obj := hobj
  existsUnique_hom := fun _ _ _ _ _ _ φu φy ψu ψy m n hfu hey hu hy hw hm hn hmn =>
    existsUnique_hom_of_square hinv hpush hmul hcomp
      (isGluingSquare_changedColour hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂')
      φu φy ψu ψy m n hfu hey hu hy hw hm hn hmn

end LanglandsTheory.Hecke

end
