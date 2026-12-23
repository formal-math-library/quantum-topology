/-
Covectors conormal to a knot in Euclidean space, and slices of space-time.
-/
import Canon.Geometry.Manifold.CotangentBundle
import Canon.KnotContact.Conormal
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Conormal covectors of a knot and slices of space-time

## Main definitions

* `KnotContact.conormalCovectors K`
* `KnotContact.timeSlice t`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace KnotContact

/-- The non-zero covectors at the points of a knot that vanish on its tangent lines. -/
def conormalCovectors (K : SpaceKnot) : Set (Manifold.CotangentBundle 𝓘(ℝ, Space) Space) :=
  {q | q.2 ≠ 0 ∧ ∃ s, K 0 s = q.proj ∧ (q.2 : Space →L[ℝ] ℝ) (deriv (K 0) s) = 0}

/-- The point as a Euclidean space. -/
abbrev PointSpace : Type := EuclideanSpace ℝ (Fin 0)

/-- The slice of space-time at a time. -/
def timeSlice (t : ℝ) : TopCat.of Space ⟶ TopCat.of (Space × (PointSpace × ℝ)) :=
  TopCat.ofHom ⟨fun x => (x, 0, t), by fun_prop⟩

end KnotContact

end
