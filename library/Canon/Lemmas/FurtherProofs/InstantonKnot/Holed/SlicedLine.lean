/-
Slices of the product of a surface and a torus.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTensor

/-!
# Slices of the product of a surface and a torus

The product of a surface `B` and the two-dimensional torus is cut along `B × S¹ × {t}`.

## Main definitions

* `FurtherProofs.InstantonKnot.torusPoint`: the point of the torus with two coordinates.
* `FurtherProofs.InstantonKnot.slicedLine`: a line over the product, restricted to a slice.
* `FurtherProofs.InstantonKnot.squareCircle`: a side of the flat torus of area `π`.
-/

open scoped Manifold ContDiff Real
open Set Manifold Manifold.FlatTorus

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The point of the torus with these coordinates. -/
def torusPoint (q : FlatTorus 1) (t : AddCircle (1 : ℝ)) : FlatTorus 2 :=
  fun i => if i = 1 then t else q 0

theorem torusPoint_proj (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    torusPoint (proj y) (t : AddCircle (1 : ℝ)) = proj !₂[y 0, t] := by
  funext i
  fin_cases i <;> simp [torusPoint, proj]

/-- The line over `B × S¹` in which the line over `B × T²` is restricted to a slice. -/
def slicedLine {B : Type*} {m n : ℕ} (g : FlatTorus 2 → Matrix (Fin n) (Fin n) ℂ)
    (Q : B → Matrix (Fin m) (Fin m) ℂ) (f : B → FlatTorus 2) (t : AddCircle (1 : ℝ))
    (p : B × FlatTorus 1) : Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  tensorLine (Q p.1) (g (torusPoint p.2 t + f p.1))

/-- The circle of length `√π`. -/
def squareCircle : MetricFrame (𝓡 1) (FlatTorus 1) 1 :=
  .ofFrame (e := fun i q => (√π)⁻¹ • torusFrame i q) <| by
    have h : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 Real.pi_pos)
    convert isLocalFrameOn_matrix_smul (isLocalFrameOn_torusFrame (d := 1))
      (A := Matrix.diagonal fun _ => (√π)⁻¹) (by simpa using h) using 3 with i q
    obtain rfl := Subsingleton.elim i 0
    simp

end FurtherProofs.InstantonKnot
