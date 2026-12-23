/-
Operators of the torus with one marked point.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairComponent
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.HalfShift

/-!
# Operators of the torus from the half translation

Two points are made in a disc of the torus, moved by the half translation and read in the same disc.

## Main definitions

* `LevelVacua.shiftOperator`: the operator.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct Manifold ContDiff

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ) {D : MarkedSurface}
  {m : (circleTorus {1 / 2}).points} {n : D.points} {c : _}
  {G : ((circleTorus {1 / 2}).union D).Glueing (sumInl _ _ m) (sumInr _ _ n) c
    (circleTorus {1 / 4, 3 / 4})}

/-- **The operator of the torus** which makes two points in a disc, moves them by the half
translation and reads them in the same disc. -/
def shiftOperator {l l' : D.points → Λ} {f g : ℝ → Λ}
    (h : IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk D l) (Z := circleLabeled _ f) G)
    (h' : IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk D l') (Z := circleLabeled _ g) G)
    (h₁ : g (1 / 4) = f (3 / 4)) (h₂ : g (3 / 4) = f (1 / 4)) (t : V.obj (Labeled.mk D l))
    (τ : Module.Dual ℂ (V.obj (Labeled.mk D l'))) :
    Module.End ℂ (V.obj (circleLabeled {1 / 2} fun _ => LabelSet.one)) :=
  (TensorProduct.rid ℂ _).toLinearMap ∘ₗ τ.lTensor _ ∘ₗ pairComponent V h' ∘ₗ
    (V.map (halfShiftHom f g h₁ h₂)).hom.hom ∘ₗ pairEmbedding V h ∘ₗ
      (TensorProduct.mk ℂ _ _).flip t

end LevelVacua

end
