import Canon.Lemmas.Manifold3.SeifertIsotopy.TriangleRigidity.Embedding
import Canon.Published3.Coxeter.TriangleMatrix

/-!
# The Coxeter matrix of a triangle

The proofs number the three reflections of a triangle in cyclic order.  Their Coxeter matrix is the
official one.
-/

namespace Published3.Links.TriangleMatrix

/-- **The Coxeter matrix of a triangle.**  The matrix of the proofs with `α i` between the
reflections `i` and `i + 1` is the official matrix with `α 0` between the reflections `0` and `1`,
`α 2` between `0` and `2`, and `α 1` between `1` and `2`. -/
theorem triangleCoxeter_eq {α : Fin 3 → ℕ} (hα : ∀ i, 2 ≤ α i) :
    Manifold3.SeifertIsotopy.triangleCoxeter hα = triangleCoxeterMatrix (α 0) (α 2) (α 1)
      (ne_of_gt (hα 0)) (ne_of_gt (hα 2)) (ne_of_gt (hα 1)) := by
  refine CoxeterMatrix.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> rfl

end Published3.Links.TriangleMatrix
