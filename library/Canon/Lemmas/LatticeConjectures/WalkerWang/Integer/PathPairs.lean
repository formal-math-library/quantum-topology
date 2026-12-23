import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Pairs of points along a path of chords

A closed curve runs along chords from entries `x k` to exits `y k`, and passes from the exit of
each chord to the entry of the next. The sum of a kernel over the pairs of points in the order of
the curve, an entry negative and an exit positive, may be grouped by chords or by passages; the
two groupings differ by the terms with the first entry and the last exit.

## Main results

* `LatticeConjectures.pathPairs_succ`: the change of grouping.
-/

namespace LatticeConjectures

variable {X : Type*} (B : X → X → ℤ)

/-- The kernel on two signed pairs of points, the first point of each pair negative. -/
def pairCross (p q : X × X) : ℤ :=
  B p.2 q.2 - B p.2 q.1 - B p.1 q.2 + B p.1 q.1

/-- The kernel summed over the pairs of points of the first `n` chords of a path, in each pair
the later point first. -/
def pathPairs (x y : ℕ → X) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n,
    ((∑ i ∈ Finset.range k, pairCross B (x k, y k) (x i, y i)) - B (y k) (x k))

/-- The sum over chords is the sum over passages, corrected at the first entry and the last
exit. -/
theorem pathPairs_succ (x y : ℕ → X) (n : ℕ) :
    pathPairs B x y (n + 1) =
      (∑ k ∈ Finset.range n, ((∑ i ∈ Finset.range k,
          pairCross B (x (k + 1), y k) (x (i + 1), y i)) - B (x (k + 1)) (y k))) +
        (∑ k ∈ Finset.range n,
          (B (y n) (y k) - B (y n) (x (k + 1)) - B (y k) (x 0) + B (x (k + 1)) (x 0))) -
        B (y n) (x 0) := by
  induction n with
  | zero => simp [pathPairs]
  | succ n ih =>
    have h : pathPairs B x y (n + 1 + 1) = pathPairs B x y (n + 1) +
        ((∑ i ∈ Finset.range (n + 1), pairCross B (x (n + 1), y (n + 1)) (x i, y i)) -
          B (y (n + 1)) (x (n + 1))) := Finset.sum_range_succ _ (n + 1)
    rw [h, ih, Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
    have hs : ∀ f : X → ℤ, ∑ i ∈ Finset.range n, f (x i) =
        f (x 0) + ∑ i ∈ Finset.range n, f (x (i + 1)) - f (x n) := fun f => by
      have h₁ := Finset.sum_range_succ (fun i => f (x i)) n
      have h₂ := Finset.sum_range_succ' (fun i => f (x i)) n
      linarith
    simp only [pairCross, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ]
    rw [hs fun z => B (y (n + 1)) z, hs fun z => B (x (n + 1)) z]
    ring

end LatticeConjectures
