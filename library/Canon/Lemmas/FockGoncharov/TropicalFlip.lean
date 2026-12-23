import Canon.FockGoncharov.Atlas
import Canon.Lemmas.FockGoncharov.PositiveValue

/-!
# The tropical flip of the `X`-coordinates

The tropical values of the coordinates of the charts of the atlas of the `X`-space are computed
by the recursion that replaces, in the flip, the sum by `max`, the product by `+`, the inverse
by `-` and `1` by `0`. This file holds that recursion and proves that it computes them; so the
tropical values exist at every point with integer coordinates, and they are unique.

## Main results

* `FockGoncharov.hasTropicalValue_xFlip_tropXFlip`: one flip.
* `FockGoncharov.hasTropicalValue_xChart_tropXChart`: a sequence of flips.
* `FockGoncharov.hasTropicalValue_xAtlas`: the coordinates of the charts of the atlas.
-/

namespace FockGoncharov

open TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E]

/-- The change of the coordinates of an integral tropical point of the `X`-space under the flip
of the graph `Γ` at the edge `k`: the tropical form of `xFlip`, with `max` for the sum, `+` for
the product, `-` for the inverse and `0` for `1`. The coordinate of `k` changes its sign. Let
the ends at the two vertices of `k` be `(k, false), p, q` and `(k, true), r, s`
counterclockwise. To the coordinate of every other edge, `max 0 (x k)` is added once for each of
its ends among `p, r`, and `max 0 (- x k)` is subtracted once for each of its ends among `q, s`.
At a loop nothing changes. -/
def tropXFlip (Γ : TrivalentRibbonGraph E) (k : E) (x : E → ℤ) : E → ℤ :=
  if Γ.IsLoop k then x
  else fun e =>
    if e = k then - x k
    else x e +
      ((if (Γ.rot (k, false)).1 = e then max 0 (x k) else 0) +
        (if (Γ.rot (k, true)).1 = e then max 0 (x k) else 0)) -
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then max 0 (- x k) else 0) +
        (if (Γ.rot (Γ.rot (k, true))).1 = e then max 0 (- x k) else 0))

/-- The coordinates of an integral tropical point of the `X`-space in the chart reached from the
chart `x` of the graph `Γ` by flipping, one after the other, the edges of the list `w`: the
tropical form of `xChart`. -/
def tropXChart (Γ : TrivalentRibbonGraph E) (x : E → ℤ) : List E → E → ℤ
  | [] => x
  | k :: w => tropXChart (Γ.flip k) (tropXFlip Γ k x) w

variable (Γ : TrivalentRibbonGraph E) {n m : E → ℤ} {x : E → FractionRing (MvPolynomial E ℤ)}

/-- If the rational functions `x e` have the tropical values `m e` at the point `n`, the functions
obtained from them by a flip have there the values obtained from `m` by the tropical flip. -/
theorem hasTropicalValue_xFlip_tropXFlip (k : E) (hx : ∀ e, HasTropicalValue n (x e) (m e))
    (e : E) : HasTropicalValue n (xFlip Γ k x e) (tropXFlip Γ k m e) := by
  by_cases h : Γ.IsLoop k
  · simp only [xFlip, tropXFlip, if_pos h]
    exact hx e
  · simp only [xFlip, tropXFlip, if_neg h]
    by_cases he : e = k
    · simp only [if_pos he]
      exact (hx k).inv
    · simp only [if_neg he]
      have H1 := hasTropicalValue_one.add (hx k)
      have H2 := (hasTropicalValue_one.add (hx k).inv).inv
      have key := ((hx e).mul
        ((H1.ite (P := (Γ.rot (k, false)).1 = e) hasTropicalValue_one).mul
          (H1.ite (P := (Γ.rot (k, true)).1 = e) hasTropicalValue_one))).mul
        ((H2.ite (P := (Γ.rot (Γ.rot (k, false))).1 = e) hasTropicalValue_one).mul
          (H2.ite (P := (Γ.rot (Γ.rot (k, true))).1 = e) hasTropicalValue_one))
      convert key using 1
      split_ifs <;> ring

/-- The tropical transition map along a sequence of flips computes the tropical values of the
transition map of the coordinates along it. -/
theorem hasTropicalValue_xChart_tropXChart (w : List E)
    (hx : ∀ e, HasTropicalValue n (x e) (m e)) (e : E) :
    HasTropicalValue n (xChart Γ x w e) (tropXChart Γ m w e) := by
  induction w generalizing Γ x m with
  | nil => exact hx e
  | cons j w ih => exact ih (Γ.flip j) (hasTropicalValue_xFlip_tropXFlip Γ j hx)

/-- The tropical values of the coordinates of the charts of `xAtlas Γ` at the point with the
coordinates `n` in the chart of `Γ` are given by the tropical transition maps. -/
theorem hasTropicalValue_xAtlas (n : E → ℤ) (w : List E) (e : E) :
    HasTropicalValue n (xAtlas Γ w e) (tropXChart Γ n w e) :=
  hasTropicalValue_xChart_tropXChart Γ w (fun e => hasTropicalValue_X e) e

end FockGoncharov
