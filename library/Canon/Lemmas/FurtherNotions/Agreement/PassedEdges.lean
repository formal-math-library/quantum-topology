import Canon.Lemmas.Checks.Triangulation.SpaceSigns
import Canon.FurtherNotions.GluingFlattening

/-!
# The log-parameter along a path in the link of a vertex

The sign with which an edge counts in the log-parameter along a path tells whether the path passes
it counterclockwise as viewed from the vertex.

## Main results

* `FurtherNotions.linkLogParam_eq_sum_sign`: the sum over the edges passed, with these signs.
-/

noncomputable section

namespace FurtherNotions

open FlattenedBloch
open Checks.OrderedGluing (frameDet orderSign cornerSign_orderSign)

variable {K : OrderedGluing} {ε : Fin K.numTet → ℤ} {m : ℕ}
  {γ : Fin m → Fin K.numTet × Fin 4 × Fin 4} {a c : Fin m → Fin 4}

open Classical in
/-- **The log-parameter along a path in the link of a vertex is the signed sum over the edges
passed.** Place each tetrahedron passed in space, in its orientation, with the vertices `p k`, and
let the path cross it from the point `x k` to the point `y k`, passing the edge from the corner
`a k` at the vertex to `c k`. The sign of this edge is `1` if the turn from `x k` to `y k` round it
is counterclockwise as viewed from `a k`, and `-1` if it is clockwise. -/
theorem linkLogParam_eq_sum_sign (F : Fin K.numTet → Flattening)
    (p : Fin m → Fin 4 → Fin 3 → ℝ) (hp : ∀ k, orderSign (p k) = ε (γ k).1)
    (hc : ∀ k, (γ k).2.1 ≠ (γ k).2.2 → Function.Injective ![a k, (γ k).2.1, (γ k).2.2, c k])
    (x y : Fin m → Fin 4 → ℝ) (hx : ∀ k, x k (γ k).2.1 = 0 ∧ 0 < x k (γ k).2.2 ∧ ∑ i, x k i = 1)
    (hy : ∀ k, y k (γ k).2.2 = 0 ∧ 0 < y k (γ k).2.1 ∧ ∑ i, y k i = 1) :
    linkLogParam K ε F γ a = ∑ k with (γ k).2.1 ≠ (γ k).2.2,
      (SignType.sign (frameDet (∑ i, x k i • p k i - p k (a k)) (∑ i, y k i • p k i - p k (a k))
        (p k (a k) - p k (c k))) : ℤ) • ε (γ k).1 • (F (γ k).1).edgeParam (a k) (c k) := by
  have h4 : ∀ a i j c : Fin 4, Function.Injective ![a, i, j, c] →
      OrderedGluing.fourth a i j = c := by decide
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [← hp, cornerSign_orderSign _ (hc k h) (hx k).1 (hy k).1 (hx k).2.1 (hy k).2.1 (hx k).2.2
      (hy k).2.2, h4 _ _ _ _ (hc k h)]
  · rw [not_not.1 h, OrderedGluing.cornerSign]
    simp

end FurtherNotions

end
