/-
The gluing map of the two tubes of a lens space is that of a gluing matrix.
-/
import Canon.Lemmas.Skein.LensSpace.Swap
import Canon.Published2.LensSpace.GluingMatrix

/-!
# The gluing map of the tubes of a lens space

The proofs glue thickened tori around the two cores of a lens space by `Skein.Lens.gluing`.  This is
the official gluing map of the boundary tori with the matrix `-(a p; b q)`, and it reverses the
heights.

## Main results

* `Published2.Links.LensSpace.gluing_eq`: the gluing maps agree.
* `Published2.Links.LensSpace.torusChart_gluingMap`: the official gluing map identifies the common
  boundary torus of the two solid tori of a lens space.
-/

open Metric
open scoped Manifold ContDiff

namespace Published2.Links.LensSpace

open Published2.LensSpace Skein.Lens

/-- The gluing matrix `-(a p; b q)`. -/
def negMatrix {a b : ℤ} {p : ℕ} {q : ℤ} (h : a * q - b * p = -1) : GluingMatrix where
  toMatrix := !![-a, -p; -b, -q]
  det_toMatrix := by rw [Matrix.det_fin_two_of]; linarith

/-- **The gluing maps agree**: the tubes of a lens space are glued in the proofs by the official
gluing map with the matrix `-(a p; b q)`, while the heights change their signs. -/
theorem gluing_eq {a b : ℤ} {p : ℕ} {q : ℤ} (h : a * q - b * p = -1) :
    gluing a b p q = Prod.map (negMatrix h).gluingMap Neg.neg := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-- The common boundary of the two solid tori of a lens space has two charts, one from each side.
The official gluing map is the change between them. -/
theorem torusChart_gluingMap {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
    {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hπ : IsCover p q o π) (hp : p ≠ 0) {a b : ℤ}
    (h : a * q - b * p = -1) (x : Circle × Circle) :
    torusChart p (-a) (π ∘ swap) (x, 0) = torusChart p q π ((negMatrix h).gluingMap x, 0) := by
  rw [hπ.torusChart_swap hp h, gluing_eq h, Prod.map_apply, neg_zero]

end Published2.Links.LensSpace
