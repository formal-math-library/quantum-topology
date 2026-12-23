/-
The independent tuples of vectors of a coordinate space form the Stiefel manifold.
-/
import Canon.Geometry.Manifold.Instances.Grassmannian
import Canon.Lemmas.CobordismGeneral.Values.IndependentPaths

/-!
# Independent tuples of vectors and the Stiefel manifold

`CobordismGeneral.Values.independentTuples k n` is the set of the linearly independent `k`-tuples
of vectors of `ℝⁿ`, in the space of all `k`-tuples.  The official `StiefelManifold ℝ V k` is the
space of the `k`-frames of `V`, the linearly independent `k`-tuples of vectors of `V`.

## Main results

* `Published2.Links.Frames.independentTuples_eq_range`: the independent tuples are the points of
  the Stiefel manifold of `ℝⁿ`.
* `Published2.Links.Frames.independentTuplesHomeo`: the two spaces are homeomorphic, a tuple going
  to itself.
-/

open CobordismGeneral.Values

namespace Published2.Links.Frames

/-- **The independent tuples are the Stiefel manifold**: a `k`-tuple of vectors of `ℝⁿ` lies in
`independentTuples k n` exactly when it is a point of the Stiefel manifold of the `k`-frames of
`ℝⁿ`, for all `k` and `n`. -/
theorem independentTuples_eq_range (k n : ℕ) :
    independentTuples k n = Set.range (Subtype.val : StiefelManifold ℝ (Fin n → ℝ) k → _) :=
  Subtype.range_coe.symm

/-- The space of the independent `k`-tuples of vectors of `ℝⁿ` is homeomorphic to the Stiefel
manifold of the `k`-frames of `ℝⁿ`. -/
def independentTuplesHomeo (k n : ℕ) :
    independentTuples k n ≃ₜ StiefelManifold ℝ (Fin n → ℝ) k :=
  Homeomorph.refl _

/-- The homeomorphism sends a tuple to itself. -/
@[simp]
theorem coe_independentTuplesHomeo {k n : ℕ} (v : independentTuples k n) :
    (independentTuplesHomeo k n v).1 = v.1 :=
  rfl

end Published2.Links.Frames
