/-
Fillings with the split neck of the model of a fold in a chart.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams

/-!
# Split necks

When the waist of a fold is replaced by the two balls of the split diagram, the filling has in the
chart of the fold the two parts `seam ≤ |x₀|` of the surface of the model: the rest of the sheet,
ending on the ball on the side `false`, and the tip, a disc ending on the ball on the side `true`.

## Main definitions

* `Lasagna.FoldModel.IsSplitNeck`: the surface and the balls of a filling in such a chart.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna.FoldModel

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

/-- In the positive chart `q` on `U` the filling `F` is the model with its waist replaced by the
two balls of the split diagram. -/
structure IsSplitNeck (q : Space → W) (U : Set Space)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim sideLink Ls)) : Prop where
  /-- The chart is defined on an open set. -/
  isOpen : IsOpen U
  /-- It covers the model as far as the tip. -/
  closedBall_subset : closedBall (0 : Space) 4 ⊆ U
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ q U
  /-- It is injective. -/
  injOn : InjOn q U
  /-- It preserves orientation. -/
  preservesAt : ∀ x ∈ U, (Manifold.Orientation.euclidean 4).PreservesAt o q x
  /-- It runs in the interior. -/
  isInteriorPoint : ∀ x ∈ U, (𝓡∂ 4).IsInteriorPoint (q x)
  /-- The first two balls are those of the split diagram. -/
  ball_eq : ∀ b, ∀ p ∈ closedBall (0 : Space) 1,
    (F.ball (.inl b)).toFun p = q (splitCentre b + (1 / 4 : ℝ) • p)
  /-- The others miss the chart. -/
  notMem_image : ∀ x ∈ U, ∀ j, q x ∉ (F.ball (.inr j)).image
  /-- The surface is that of the model beyond the seams. -/
  carrier_iff : ∀ x ∈ U, q x ∈ F.surface.carrier ↔ x ∈ surface ∧ seam ≤ |x 0|
  /-- Its positive bases are those of the model. -/
  mem_frames : ∀ p ∈ orientedFrames, p.1.proj ∈ closedBall (0 : Space) 4 → seam ≤ |p.1.proj 0| →
    Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) q) (tangentMap (𝓡 4) (𝓡∂ 4) q) p ∈ F.surface.frames
  /-- Its framing is that of the model. -/
  mem_normal : ∀ x ∈ surface, x ∈ closedBall (0 : Space) 4 → seam ≤ |x 0| →
    tangentMap (𝓡 4) (𝓡∂ 4) q (framing x) ∈ F.surface.normal

end Lasagna.FoldModel

end
