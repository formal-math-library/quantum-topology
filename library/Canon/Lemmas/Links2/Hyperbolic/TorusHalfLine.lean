/-
The product of the torus and an open half-line in the product of two circles and a closed one.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The torus and the half-line

The product of the torus `(ℝ / ℤ)²` and the half-line `(1, ∞)` is embedded in the product of two
circles and the half-line `[1, ∞)`.
-/

open Set Topology

noncomputable section

namespace Published2.Hyperbolic

/-- The embedding of `(ℝ / ℤ)² × (1, ∞)` into `S¹ × S¹ × [1, ∞)`. -/
def torusHalfLine (p : (UnitAddCircle × UnitAddCircle) × Ioi (1 : ℝ)) :
    Circle × Circle × Ici (1 : ℝ) :=
  (p.1.1.toCircle, p.1.2.toCircle, inclusion Ioi_subset_Ici_self p.2)

theorem isEmbedding_torusHalfLine : IsEmbedding torusHalfLine := by
  have h : IsEmbedding (AddCircle.toCircle : UnitAddCircle → Circle) := by
    rw [← funext (AddCircle.homeomorphCircle_apply one_ne_zero)]
    exact Homeomorph.isEmbedding _
  exact (h.prodMap (h.prodMap (IsEmbedding.inclusion _))).comp
    (Homeomorph.prodAssoc UnitAddCircle UnitAddCircle (Ioi (1 : ℝ))).isEmbedding

theorem torusHalfLine_coe (x y : ℝ) (t : Ioi (1 : ℝ)) :
    torusHalfLine ((x, y), t) = (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y),
      inclusion Ioi_subset_Ici_self t) := by
  rw [torusHalfLine, AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, div_one]

theorem range_torusHalfLine : range torusHalfLine = {p | 1 < (p.2.2 : ℝ)} := by
  refine Subset.antisymm (range_subset_iff.2 fun p => p.2.2) fun ⟨u, v, t⟩ ht => ?_
  have h := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective
  obtain ⟨x, rfl⟩ := h u
  obtain ⟨y, rfl⟩ := h v
  refine ⟨((x, y), ⟨t, ht⟩), ?_⟩
  rw [torusHalfLine, AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply]

end Published2.Hyperbolic
