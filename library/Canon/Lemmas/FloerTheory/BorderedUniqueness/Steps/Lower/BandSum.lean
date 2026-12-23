/-
Band sums of a circle with a parallel copy of another along a band path.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision

/-!
# Band sums

Let `G` be positive bands about disjoint circles, `s` and `j` two of them.  A band path from `s` to
`j` is a rectangle from the positive side of the one to that of the other, equal to the band
coordinates near both ends and off the other circles and a set `B`, such that the circle `s`
misses `B` from before the rectangle to the angle `2π`.  The band sum of width `ε` and height `η`
along it replaces the circle `s` by the sum of it and the copy of `j` at height `η`.  It is `s`
outside the rectangle, the copy outside the rectangle, and two strands in the rectangle that are
the graphs `x = ± g y`.

For small waves of the bands with zeros at `0` and `π` the band sum is then a translate of them
away from the rectangle and the copy, which is the first step back along a slide of lower
circles.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.IsBandPath`: a band path.
* `FloerTheory.BorderedUniqueness.Lower.IsBandSum`: the circles after the band sum.
-/

open Set Function Manifold FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*}

/-- The rectangle of width `ε` of a path, up to the height `h`. -/
def pathRect (ψ : ℝ × ℝ → S) (ε h : ℝ) : Set S :=
  ψ '' (Icc (-ε) ε ×ˢ Icc 0 h)

/-- **A band path** from the circle `s` to the circle `j` off `B`: near its two ends the positive
band coordinates about the angles `u₀` and `w₀`, in between off the other bands, and `B` misses
the circle `s` from the start of the path to the angle `2π`. -/
structure IsBandPath (G : n → ℝ × ℝ → S) (B : Set S) (s j : n) (ψ : ℝ × ℝ → S)
    (u₀ w₀ δ : ℝ) : Prop where
  /-- The circles are different. -/
  ne : s ≠ j
  /-- The bands are positive. -/
  positive : ∀ k, Isotopy.IsPositiveAt (G k) 0
  /-- The margin is positive. -/
  pos : 0 < δ
  /-- It is below a third. -/
  lt : δ < 1 / 3
  /-- The path starts in the second half of the circle. -/
  start : π < u₀ - δ ∧ u₀ + δ < 2 * π
  /-- The rectangle is smooth, injective and nowhere singular near the path. -/
  chart : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ U ∧ InjOn ψ U ∧
    ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ p
  /-- At the start it is the band of `s`. -/
  apply_start : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ → ψ (x, y) = G s (u₀ + x, y)
  /-- At the end it is the band of `j`, turned round. -/
  apply_end : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ → ψ (x, 1 - y) = G j (w₀ - x, y)
  /-- In between it meets the middle part of no band. -/
  apply_between : ∀ x y : ℝ, |x| ≤ δ → δ < y → y < 1 - δ →
    ∀ k (p : ℝ × ℝ), |p.2| ≤ δ → ψ (x, y) ≠ G k p
  /-- It misses the set. -/
  disjoint : Disjoint (pathRect ψ δ 1) B
  /-- The circle `s` misses the set from the path to the angle `2π`. -/
  gap : ∀ u ∈ Icc (u₀ - δ) (2 * π), G s (u, 0) ∉ B

/-- **The band sum** of width `ε` and height `η` along a path: the other circles are the cores and
the circle `s` consists of the core and the copy of `j`, both outside the rectangle, and two
strands `x = ± g y` in it. -/
structure IsBandSum (G : n → ℝ × ℝ → S) (s j : n) (ψ : ℝ × ℝ → S) (u₀ w₀ ε η : ℝ)
    (c : n → Circle → S) : Prop where
  /-- The width and the height are positive. -/
  pos : 0 < ε ∧ 0 < η
  /-- The circles are embedded. -/
  isSmoothEmbedding : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)
  /-- They are disjoint. -/
  disjointCircles : Pairwise fun k l => Disjoint (range (c k)) (range (c l))
  /-- The other circles are the cores. -/
  range_other : ∀ k, k ≠ s → range (c k) = range fun u => G k (u, 0)
  /-- The slid circle. -/
  range_slid : ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 (1 - η)) ∧ g 0 = ε ∧ g (1 - η) = ε ∧
    (∀ y ∈ Icc 0 (1 - η), 0 < g y ∧ g y ≤ ε) ∧
    (∀ y ∈ Ioo 0 (1 - η), DifferentiableAt ℝ g y) ∧
    range (c s) = (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
      (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
      ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η))

end FloerTheory.BorderedUniqueness.Lower

end
