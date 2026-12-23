/-
Translates of framed immersed spheres are their parallel copies.
-/
import Canon.Lemmas.DiscEmbedding.GeneralData
import Canon.Published3.Manifold.ParallelCopy

/-!
# Parallel copies of framed immersed spheres

The proof of the disc embedding theorem translates a framed immersed sphere by a vector of its
framing.  This is the official parallel copy.

## Main result

* `Published3.Links.translate_eq_parallelCopy`.
-/

open Manifold Set
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- **Parallel copies** agree: the translate of a framed immersed sphere along a vector of its
framing is its parallel copy. -/
theorem translate_eq_parallelCopy (g : FramedImmersedSphere M) (v : EuclideanSpace ℝ (Fin 2))
    (h : HasTransverseDoublePointsOn (𝓡 2) (g.pushoff v) univ) :
    DiscEmbedding.translate g v h = parallelCopy g v h := by
  have h1 : (DiscEmbedding.translate g v h).toFun = (parallelCopy g v h).toFun :=
    funext fun p => congrArg (fun w => g.toFun (p.1, w)) (add_comm p.2 v)
  cases h2 : DiscEmbedding.translate g v h
  cases h3 : parallelCopy g v h
  rw [h2, h3] at h1
  congr

end Published3.Links
