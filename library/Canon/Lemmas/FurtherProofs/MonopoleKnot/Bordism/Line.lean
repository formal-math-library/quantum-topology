/-
Bordisms which are the product of the line and a slice, with any metric.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Lines

The product of the line and a three-manifold, with any metric between the ends, is a bordism from
one slice to another if both slices are identified with the three-manifold.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.IsLine X f c`: the condition.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

/-- The map `c` identifies the bordism `X` with the product of the line and the slice `Y`, and the
slice `Y'` is compared to `Y` by the diffeomorphism `f`. -/
structure IsLine {Y Y' : FramedSlice} (X : Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y')
    (f : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.Slice) (c : OpenPartialHomeomorph (ℝ × Y.Slice) X.Space) : Prop
    extends Y.metric.cylinder.IsPositive X.frame c where
  source_eq : c.source = univ
  target_eq : c.target = univ
  incoming (p : ℝ × Y.Slice) : p.1 < 0 → (X.incoming 0).map p = c (p.1 - 1, p.2)
  outgoing (p : ℝ × Y'.Slice) : 0 < p.1 → (X.outgoing 0).map p = c (p.1 + 1, f p.2)

end FurtherProofs.MonopoleKnot.Bordism
