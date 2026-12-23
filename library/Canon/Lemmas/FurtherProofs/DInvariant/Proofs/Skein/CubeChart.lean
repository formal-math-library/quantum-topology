import Canon.Lemmas.Knot.GaussLinking

/-!
# Coordinate balls of `ℝ³` in coordinates

The Gauss linking integral is computed for curves in `ℝ × ℝ × ℝ`, whereas framed links live in
`EuclideanSpace ℝ (Fin 3)`. This file translates between the two: the standard ball of the skein
relations is the coordinate cube `FurtherProofs.DInvariant.GaussLinking.cube`, and a map `φ` of
Euclidean 3-space becomes the map `Skein.cubeMap φ` of `ℝ × ℝ × ℝ`. -/

open Set

open scoped ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-- The point of Euclidean 3-space with the coordinates `(x, y, z)`. -/
def ofCoords3 : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with
      | 0 => ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
      | 1 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      | 2 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The point with the coordinates `(x, y, z)`, written out. -/
theorem ofCoords3_apply (q : ℝ × ℝ × ℝ) : ofCoords3 q = !₂[q.1, q.2.1, q.2.2] := by
  ext i
  fin_cases i <;> rfl

/-- The coordinates of the point with the coordinates `q` are `q`. -/
@[simp]
theorem coords3_ofCoords3 (q : ℝ × ℝ × ℝ) : coords3 (ofCoords3 q) = q := by
  rw [ofCoords3_apply, coords3_apply]
  rfl

/-- A point is the point with its coordinates. -/
@[simp]
theorem ofCoords3_coords3 (x : EuclideanSpace ℝ (Fin 3)) : ofCoords3 (coords3 x) = x :=
  coords3_injective (coords3_ofCoords3 _)

end FurtherProofs.DInvariant.Skein
