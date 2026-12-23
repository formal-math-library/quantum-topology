import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.Links2.Proofs.DiagramStage.Equiv

/-!
# Moves of the circles of a stage

In the proofs the circles of a stage move by isotopies or by a handleslide on the surface, which
keeps its complex structure. These are the official moves of the circles of embedded diagrams
between diagrams with the same complex structure on their surface.

## Main statements

* `Published2.Links.DiagramStage.isCircleStep_iff`
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.Links.DiagramStage

open HeegaardDiagram

variable {M : Canon.ClosedOrientedManifold 3} {A B : MOV.Stage M}

/-- **Moves of the circles.** The circles of one stage move to those of another exactly when the
embedded diagrams of the stages differ by an official move of the circles and give their common
surface in the manifold the same complex structure. -/
theorem isCircleStep_iff (hA : MOV.IsSide A.side) (hB : MOV.IsSide B.side) :
    MOV.Stage.IsCircleStep A B ↔ (ofStage A hA).IsCircleMove (ofStage B hB) ∧
      ∃ e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface, B.map ∘ e = A.map := by
  constructor
  · rintro ⟨hside, e, hmap, hw, h⟩
    exact ⟨⟨congrArg closure hside, congrArg compl hside, MOV.realDiffeomorph e, hmap, hw, h⟩,
      e, hmap⟩
  · rintro ⟨⟨-, hside, f, hf, hw, h⟩, e, hmap⟩
    obtain rfl : MOV.realDiffeomorph e = f := Diffeomorph.ext fun x =>
      B.placed.isEmbedding.injective ((congrFun hmap x).trans (congrFun hf x).symm)
    exact ⟨compl_injective hside, e, hmap, hw, h⟩

end Published2.Links.DiagramStage
