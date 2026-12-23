/-
Level moves with one saddle that joins components.
-/
import Canon.Lemmas.Lasagna.Twist.Saddle.Basic

/-!
# Merges

A merge is a level move which passes one critical point, a saddle, at an inner time, and after
which the part of the link in the chart lies on one connected set of points.  These are the bands
which send framings forward.

## Main definitions

* `Lasagna.SphereLink.IsMergeMove q V G K K'`: the merge.
-/

open scoped Manifold ContDiff Topology
open Set
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.SphereLink

/-- A level move which has one saddle and joins what it moves: the levels have one critical point
at their zeros, at a time `s₀` strictly between `0` and `1`, where the second derivative takes
both signs, and the zeros of the last level form a preconnected set. -/
structure IsMergeMove (q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (V : Set Slice) (G : ℝ × ℂ → ℝ) (K K' : SphereLink) : Prop where
  /-- It is a level move. -/
  isLevelMove : IsLevelMove q V G K K'
  /-- It has one saddle. -/
  saddle : ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∃ w₀ : ℂ, ((w₀, 0) : Slice) ∈ V ∧ G (s₀, w₀) = 0 ∧
    fderiv ℝ (fun z => G (s₀, z)) w₀ = 0 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ((w, 0) : Slice) ∈ V → G (s, w) = 0 →
      fderiv ℝ (fun z => G (s, z)) w = 0 → s = s₀ ∧ w = w₀) ∧
    ∃ u v : ℂ, fderiv ℝ (fderiv ℝ fun z => G (s₀, z)) w₀ u u < 0 ∧
      0 < fderiv ℝ (fderiv ℝ fun z => G (s₀, z)) w₀ v v
  /-- Afterwards what is in the chart is connected. -/
  connected : IsPreconnected {w : ℂ | ((w, 0) : Slice) ∈ V ∧ G (1, w) = 0}

end Lasagna.SphereLink

end
