/-
A path of imaginary forms is a path of pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs

/-!
# Paths of forms as paths of pairs

## Main results

* `FurtherProofs.Orbifold.imaginaryPair_pathForm`: a path of imaginary forms as a path of pairs.
-/

open scoped Manifold Quaternion BoundedContinuousFunction Topology
open Set MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (consForm imaginaryPair imaginaryPart pathForm toForm_imaginaryPart)

set_option maxSynthPendingDepth 3

/-- A path of imaginary forms as a path of pairs. -/
theorem imaginaryPair_pathForm {X : Type*} {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {p : ℝ × X} (h : ∀ i, (a p.1 p.2 i).re = 0) :
    (imaginaryPair (imaginaryPart (pathForm a p))).1 = WithLp.toLp 2 (0, a p.1 p.2) :=
  (consForm 3 ℍ[ℝ]).symm_apply_eq.2
    (toForm_imaginaryPart (a := pathForm a p) fun i => Fin.cases rfl h i)

end FurtherProofs.Orbifold
