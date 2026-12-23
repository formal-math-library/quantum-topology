/-
The derivative of a map of a manifold into a normed space, on tangent vectors.
-/
import Canon.Lemmas.FloerAnalysis.EN.Taming

/-!
# The derivative of a map of a manifold into a normed space, on tangent vectors

## Main results

* `SeidelSmith.derivAt`: the derivative of a map of a manifold into a normed space, on tangent
  vectors.
-/

open Bundle Set Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W} {θ : W → W →L[ℝ] ℝ}

/-- The derivative of a map of a manifold into a normed space, on tangent vectors. -/
def derivAt (e : X → W) (x : X) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] W :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) e x

end SeidelSmith
