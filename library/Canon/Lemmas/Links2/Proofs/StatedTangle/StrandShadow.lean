import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.ShadowPosition
import Canon.Published2.SurfaceTangle
import Canon.Published2.SurfaceTangle.StrandShadow

/-!
# The shadows of the strands of a tangle

The proofs project the strands of a tangle, which are framed curves, to the surface.  Officially the
strands are bands.  When the bands run along the curves, the two kinds of shadows agree.

## Main result

* `Published2.Links.StatedTangle.IsBandsOf.exists_strandShadow`
-/

open Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **The shadows of the strands.**  If the bands of an official tangle `T` run along the framed
curves of a tangle `α` of the proofs, then `T` is presented by bands whose official shadows are the
shadows of the strands of `α`, at all times of the strands. -/
theorem IsBandsOf.exists_strandShadow {α : Canon.Skein.StatedTangle F}
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (h : IsBandsOf α T) :
    ∃ (c : Fin α.numLoops → ℝ × ℝ → F × ℝ) (a : Fin α.numArcs → ℝ × ℝ → F × ℝ),
      SurfaceTangle.IsPresentation (𝓡∂ 2) c a ∧ T.1.1 = bandSystemSet c a ∧
        ∀ k, ∀ t ∈ times k,
          α.toTangle.strandProj k t = SurfaceTangle.strandShadow c a k t := by
  obtain ⟨c, a, h, hT, hl, ha⟩ := h
  refine ⟨c, a, h, congrArg Prod.fst hT, fun k t ht => ?_⟩
  rcases k with i | j
  · exact congrArg Prod.fst (hl i t).1
  · exact congrArg Prod.fst (ha j t ht).1

end Published2.Links.StatedTangle
