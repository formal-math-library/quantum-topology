import Canon.Lemmas.Knot.TangleClosure.Existence
import Canon.Published3.Braid.PathTangle

/-!
# The tangle of moving points

The tangle of the graphs of `n` paths in the open disc, which the proofs use to close a braid, is
the official geometric braid of `n` moving points.

## Main results

* `Published3.Links.ofPaths_eq_pathTangle`
-/

open Metric Set
open scoped ContDiff

namespace Published3.Links

open Knot

/-- **The geometric braid of moving points.** The tangle of `n` paths in the proofs is the official
one. -/
theorem ofPaths_eq_pathTangle {n : ℕ} (Z : Fin n → ℝ → ℂ) (hZ : ∀ i, ContDiff ℝ ∞ (Z i))
    (hball : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Z i t ∈ ball (0 : ℂ) 1)
    (hinj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, Z i t = Z j t → i = j) :
    BalancedTangle.ofPaths Z hZ hball hinj =
      pathTangle Z hZ (fun i t ht => mem_ball_zero_iff.1 (hball i t ht))
        fun t ht i j h => hinj i j t ht h :=
  rfl

end Published3.Links
