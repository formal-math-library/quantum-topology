/-
Fillings with a round dotted sphere in a chart.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Lasagna.TwoHandle.FoldModel

/-!
# Round dotted spheres

A filling has, in a chart around a ball of `ℝ⁴`, a round 2-sphere in a hyperplane `x₃ = const`
with one ball on it, which meets it in its flat disc, when the sphere less this ball is the whole
of its surface there and the other balls stay out of the chart.  This is what the tip of a fold
becomes when its cap is completed.

## Main definitions

* `Lasagna.FoldModel.IsDottedSphere`; `Lasagna.FoldModel.sliceTriple`: the orientation.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna.FoldModel

/-- The round sphere of radius `ρ` about `c` in the hyperplane through `c` with constant `x₃`. -/
def roundSphere (c : Space) (ρ : ℝ) : Set Space := {x | ‖x - c‖ = ρ ∧ x 3 = c 3}

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

/-- The triple product of the first three coordinates. -/
def sliceTriple (a u v : Space) : ℝ :=
  a 0 * (u 1 * v 2 - u 2 * v 1) - a 1 * (u 0 * v 2 - u 2 * v 0) + a 2 * (u 0 * v 1 - u 1 * v 0)

/-- In the positive chart `q` on `ball c R` the filling `F` is a round sphere of radius `ρ` about
`c`, less the ball `none`, which meets it in its flat disc. -/
structure IsDottedSphere (q : Space → W) (c : Space) (ρ R : ℝ)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
      fun i : Option ι => i.elim roundUnknot Ls) : Prop where
  /-- The sphere has positive radius. -/
  pos : 0 < ρ
  /-- The chart reaches beyond twice the radius. -/
  two_mul_lt : 2 * ρ < R
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ q (ball c R)
  /-- It is injective. -/
  injOn : InjOn q (ball c R)
  /-- It preserves orientation. -/
  preservesAt : ∀ x ∈ ball c R, (Manifold.Orientation.euclidean 4).PreservesAt o q x
  /-- It runs in the interior. -/
  isInteriorPoint : ∀ x ∈ ball c R, (𝓡∂ 4).IsInteriorPoint (q x)
  /-- The ball on the sphere lies in the chart. -/
  image_subset : (F.ball none).image ⊆ q '' ball c R
  /-- It meets the sphere in its flat disc. -/
  image_inter : (F.ball none).image ∩ q '' roundSphere c ρ = (F.ball none).toFun '' flatDisc
  /-- The other balls miss the chart. -/
  notMem_image : ∀ x ∈ ball c R, ∀ j, q x ∉ (F.ball (some j)).image
  /-- The surface there is the sphere less the open ball. -/
  carrier_inter : F.surface.carrier ∩ q '' ball c R =
    q '' roundSphere c ρ \ (F.ball none).toFun '' ball 0 1
  /-- Its framing is normal to the hyperplane, to the same side at all points, with a length that
  depends smoothly on the point. -/
  exists_normal : ∃ l : Space → ℝ, ContDiffOn ℝ ∞ l (ball c R) ∧
    ∀ x ∈ roundSphere c ρ, 0 < l x ∧ (q x ∈ F.surface.carrier →
      tangentMap (𝓡 4) (𝓡∂ 4) q ⟨x, l x • EuclideanSpace.single 3 1⟩ ∈ F.surface.normal)
  /-- On the surface it is oriented as the boundary of the ball in the hyperplane. -/
  mem_frames : ∀ x ∈ roundSphere c ρ, q x ∈ F.surface.carrier → ∀ u v : Space,
    inner ℝ (x - c) u = 0 → inner ℝ (x - c) v = 0 → u 3 = 0 → v 3 = 0 →
    0 < sliceTriple (x - c) u v →
      (tangentMap (𝓡 4) (𝓡∂ 4) q ⟨x, u⟩, tangentMap (𝓡 4) (𝓡∂ 4) q ⟨x, v⟩) ∈ F.surface.frames

end Lasagna.FoldModel

end
