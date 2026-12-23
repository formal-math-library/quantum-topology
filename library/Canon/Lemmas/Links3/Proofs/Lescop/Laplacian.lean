import Canon.Lemmas.Lescop.KernelRecursion
import Canon.Published3.Graph.WeightedLaplacian

/-!
# The Laplacian of a linking matrix

In the proofs about potential functions the components of a link carry weights `u`, and the
Laplacian of their linking numbers `e j k` is formed.  Linking numbers are symmetric, and then this
is the official weighted Laplacian of the graph in which the edges from the component `j` to the
component `k` have the total weight `u j * e j k`.

## Main results

* `Published3.Links.LescopLaplacian.laplacian_eq`: the agreement.
-/

namespace Published3.Links.LescopLaplacian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Laplacian of a symmetric matrix of linking numbers is the official weighted Laplacian. -/
theorem laplacian_eq {e : Matrix ι ι ℤ} (he : e.IsSymm) (u : ι → ℚ) :
    Lescop.laplacian e u = weightedLaplacian fun j k => u j * (e j k : ℚ) := by
  ext j k
  rcases eq_or_ne j k with rfl | h
  · simp [Lescop.laplacian, weightedLaplacian, he.apply, mul_comm]
  · simp [Lescop.laplacian, weightedLaplacian, h]

end Published3.Links.LescopLaplacian
