/-
The dilation of the plane with the weights of the trefoil is a weighted dilation.
-/
import Canon.Lemmas.Knot.WeightedRay
import Canon.Published3.Knot.WeightedDilation

/-!
# The dilation with the weights `(2, 3)`

The proofs about the fibres of the trefoil, the link of the curve `z³ = w²` at the origin, move
points of `ℂ²` to the three-sphere by the dilations `(z, w) ↦ (λ² z, λ³ w)` with real numbers `λ`.
They are the weighted dilations with the weights `2` and `3`.

## Main results

* `Published3.Links.dilate_eq_weightedDilation`: the comparison.
-/

namespace Published3.Links

/-- The dilation of `ℂ²` with the weights of the trefoil by the real number `lam` is the weighted
dilation with the weights `2` and `3` by this number. -/
theorem dilate_eq_weightedDilation (lam : ℝ) (p : ℂ × ℂ) :
    ![(Knot.Milnor.dilate lam p).1, (Knot.Milnor.dilate lam p).2] =
      weightedDilation ![2, 3] lam ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

end Published3.Links
