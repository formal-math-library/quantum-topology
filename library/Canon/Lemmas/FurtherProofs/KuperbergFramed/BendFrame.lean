/-
The framing and the two new circles of a bend of a Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BendMorse
import Mathlib.Analysis.Complex.Circle

/-!
# The framing of a bend

In the coordinates `(x, y, w)` of a bend the surface is `x³ / 3 - x + y² - w² = 0`. A framing whose
third vector is the direction of `x` and whose first vector turns from the direction of `y` to that
of `w` is normal to this surface at two points only, one for each of the two new handles. They are
the base points of the two new circles, which are ovals in the planes `w = 0` and `y = 0`.

## Main definitions

* `bendAngle`, `bendTurn`: the angle of the first vector, and the framing.
* `bendFlip`: the symmetry of the bend which exchanges its two sides.
* `bendOval`: the oval in the plane `w = 0`; the other one is its image under the symmetry.
-/

open Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The angle by which the framing of a bend is turned about its third vector. -/
def bendAngle (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  π / 2 * smoothTransition ((1 + 4 * (p 1 - p 2)) / 2)

/-- The vector with the coordinates `v` in the frame `(0, cos ω, sin ω)`, `(0, -sin ω, cos ω)`,
`(1, 0, 0)`. -/
def bendTurn (ω : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 2, cos ω * v 0 - sin ω * v 1, sin ω * v 0 + cos ω * v 1]

/-- The symmetry of a bend which exchanges its two sides. -/
def bendFlip : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[-p 0, p 2, p 1]
  invFun p := !₂[-p 0, p 2, p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1
    simp
    ring

@[simp] theorem bendFlip_apply (p : EuclideanSpace ℝ (Fin 3)) : bendFlip p = !₂[-p 0, p 2, p 1] :=
  rfl

@[simp] theorem bendFlip_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    bendFlip.symm p = !₂[-p 0, p 2, p 1] :=
  rfl

/-- The oval of a bend in the plane `w = 0`, run through in the direction given by the sign `d`,
with its base point at `y = -√(2 / 3)`. -/
def bendOval (d : ℝ) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  bendMorse.symm !₂[d * (z : ℂ).im, -(z : ℂ).re, 0]

end FurtherProofs.KuperbergFramed

end
