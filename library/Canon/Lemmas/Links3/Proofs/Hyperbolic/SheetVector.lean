import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Coordinates
import Canon.Published3.Hyperbolic.HyperboloidModel

/-!
# The vector of a point of the upper half-space

The vector on the upper sheet of the hyperboloid that the coordinates of truncated tetrahedra use is
the official one.
-/

namespace Published3.Links.SheetVector

/-- The two vectors of a point of the upper half-space on the upper sheet agree. -/
theorem sheetVector_eq (X : Hyperbolic.UpperHalfSpace) :
    X.sheetVector = (HyperboloidModel.ofHalfSpace X : Fin 4 → ℝ) := by
  change ![(X.z.re ^ 2 + X.z.im ^ 2 + X.t ^ 2 + 1) / (2 * X.t), X.z.re / X.t, X.z.im / X.t,
      (X.z.re ^ 2 + X.z.im ^ 2 + X.t ^ 2 - 1) / (2 * X.t)] =
    ![(Complex.normSq X.z + X.t ^ 2 + 1) / (2 * X.t), X.z.re / X.t, X.z.im / X.t,
      (Complex.normSq X.z + X.t ^ 2 - 1) / (2 * X.t)]
  rw [Complex.normSq_apply, ← sq, ← sq]

end Published3.Links.SheetVector
