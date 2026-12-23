/-
The cross-ratio of an edge used in proofs, compared with the official one.
-/
import Canon.Lemmas.Links2.Proofs.Penner.Quadrilateral
import Canon.Lemmas.Teichmuller.Penner.PennerShearForm

/-!
# The cross-ratio of an edge in proofs

The proofs about shear coordinates read the cross-ratio of an edge from the lambda lengths of all
edges of a triangulation.  It is the official shear parameter in the quadrilateral around the edge.

## Main results

* `Published2.Links.Penner.sideCrossRatio_eq`: the two cross-ratios agree.
* `Published2.Links.Penner.exists_hasLambdaLengths_iff`: the quadrilateral exists exactly when the
  numbers at its edges are positive, as lambda lengths are.
-/

namespace Published2.Links.Penner

open Matrix

variable {F E : Type*} (side : F → Fin 3 → E) (y : E → ℝ) (a b : F × Fin 3)

/-- The horocycles of the vectors `v` have the centres in counterclockwise order and the numbers `y`
of the sides of two triangles as their lambda lengths: the two triangles have a common side, which
is the diagonal between the vertices `0` and `2`. -/
def HasLambdaLengths (v : Fin 4 → Fin 2 → ℝ) : Prop :=
  IsCounterclockwise v ∧ |det (of ![v 0, v 1])| = y (side a.1 (a.2 + 1)) ∧
    |det (of ![v 1, v 2])| = y (side a.1 (a.2 + 2)) ∧
    |det (of ![v 2, v 3])| = y (side b.1 (b.2 + 1)) ∧
    |det (of ![v 3, v 0])| = y (side b.1 (b.2 + 2)) ∧
    |det (of ![v 0, v 2])| = y (side a.1 a.2)

/-- **The cross-ratio of an edge.** The quotient `Teichmuller.sideCrossRatio` of the numbers `y` is
the official shear parameter of every ideal quadrilateral with these lambda lengths. -/
theorem sideCrossRatio_eq {v : Fin 4 → Fin 2 → ℝ} (h : HasLambdaLengths side y a b v) :
    (Teichmuller.sideCrossRatio side y a b : ℂ) = shearParameter v := by
  obtain ⟨h, h₁, h₂, h₃, h₄, -⟩ := h
  rw [shearParameter_eq h, h₁, h₂, h₃, h₄, Teichmuller.sideCrossRatio]

/-- The quadrilateral exists exactly when the numbers at the five edges are positive. -/
theorem exists_hasLambdaLengths_iff : (∃ v, HasLambdaLengths side y a b v) ↔
    0 < y (side a.1 (a.2 + 1)) ∧ 0 < y (side a.1 (a.2 + 2)) ∧ 0 < y (side b.1 (b.2 + 1)) ∧
      0 < y (side b.1 (b.2 + 2)) ∧ 0 < y (side a.1 a.2) :=
  exists_isCounterclockwise_iff

end Published2.Links.Penner
