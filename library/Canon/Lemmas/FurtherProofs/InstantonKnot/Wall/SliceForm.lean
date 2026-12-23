/-
Small forms in the slice through the reducible connection near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorus

/-!
# Small forms in the slice

Near the wall the anti-self-dual connections are translations, along the torus, of small forms in
the slice through the reducible connection which are orthogonal to the harmonic forms.  The
stabiliser of the reducible connection, a circle, rotates these forms.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSliceForm`: the small forms.
* `FurtherProofs.InstantonKnot.turnValue`: the rotations.
-/

open scoped Manifold Quaternion
open Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The form `w`, with norm less than `η` in `L²_1`, is in the slice through the reducible
connection and orthogonal to the harmonic forms. -/
structure IsSliceForm (r η : ℝ)
    (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ImaginaryForm 4) : Prop where
  exists_isJet : ∃ J : (wallLine r).toQuaternionBundle.imaginaryForms.jets, ‖J‖ < η ∧
    (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w
  isCoclosed : (wallLine r).toQuaternionBundle.IsCoclosed 0 fun x => toForm (w x)
  integral_eq_zero {j : Fin 4} (hj : 2 ≤ j) : ∫ x, (toForm (w x) j).imI ∂(wallMetric r).volume = 0

/-- The rotation of the multiples of `j`. -/
def turnValue (c : Circle) (a : ImaginaryForm 4) : ImaginaryForm 4 :=
  imaginaryPart (WithLp.toLp 2 fun i => lineTurn c (toForm a i))

end FurtherProofs.InstantonKnot
