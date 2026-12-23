/-
The edge labels of an ideal tetrahedron from its link triangle.
-/
import Canon.Geometry.Hyperbolic.TetrahedronShape

/-!
# The invariants of a triangle

A triangle in the plane has at each corner an invariant, the ratio of the two sides at the corner.
One of the three determines the other two. The link of a vertex of an ideal tetrahedron is such a
triangle, and its invariants are the labels of the edges.

## Main result

* `UpperHalfSpace.edgeParameters_eq_div`: the invariants of a triangle.
-/

namespace UpperHalfSpace

/-- **The invariants of a triangle.** The edge labels of the ratio of the sides at the corner `p 0`
of a triangle are the ratios of the two sides at its corners. For the triangle `0`, `1`, `z`, the
link of the vertex `∞` of `Δ(z)`, the ratio at `0` is `z`. -/
theorem edgeParameters_eq_div {p : Fin 3 → ℂ} (hp : Function.Injective p) (k : Fin 3) :
    edgeParameters ((p 2 - p 0) / (p 1 - p 0)) k = (p (k + 2) - p k) / (p (k + 1) - p k) := by
  have h : ∀ i j, i ≠ j → p i - p j ≠ 0 := fun i j hij => sub_ne_zero.2 (hp.ne hij)
  have h10 := h 1 0 (by decide)
  have h20 := h 2 0 (by decide)
  fin_cases k
  · rfl
  · change 1 / (1 - (p 2 - p 0) / (p 1 - p 0)) = (p 0 - p 1) / (p 2 - p 1)
    rw [one_sub_div h10, one_div_div, ← neg_div_neg_eq]
    congr 1 <;> ring
  · change 1 - 1 / ((p 2 - p 0) / (p 1 - p 0)) = (p 1 - p 2) / (p 0 - p 2)
    rw [one_div_div, one_sub_div h20, ← neg_div_neg_eq]
    congr 1 <;> ring

end UpperHalfSpace
