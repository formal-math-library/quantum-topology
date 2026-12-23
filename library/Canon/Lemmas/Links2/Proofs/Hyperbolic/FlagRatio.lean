/-
The ratio of the directions at a flag of an ideal tetrahedron and the official shape parameter.
-/
import Canon.Lemmas.Links2.Proofs.VolumeConjecture.ShapeParameter

/-!
# The ratio of the directions at an edge of an ideal tetrahedron

Seen along an edge of an ideal tetrahedron, the two other vertices lie in two directions.  The ratio
of these directions in the proofs is a positive multiple of the official shape parameter of the
edge.  The factor depends on the horospheres that the vectors at the vertices record.

## Main results

* `Published2.Links.IdealGluing.flagRatio_eq`: the formula with the factor.
* `Published2.Links.IdealGluing.flagRatio_eq_shapeParameter_iff`: when the two numbers are equal.
* `Published2.Links.IdealGluing.arg_flagRatio`: their arguments are always equal.
-/

open Canon.IdealTetrahedron
open VolumeConjecture.Expansion (vectorPoint)

noncomputable section

namespace Published2.Links.IdealGluing

variable {ι : Type*} (D : Canon.IdealGluing ι)

/-- The official shape parameter of the edge of a flag: the label of the edge between its first two
vertices. -/
def flagShape (F : Canon.IdealGluing.Flag ι) : ℂ :=
  UpperHalfSpace.shapeParameter (vectorPoint (D.vertex F.1 (F.2 0)))
    (vectorPoint (D.vertex F.1 (F.2 1))) (vectorPoint (D.vertex F.1 (F.2 2)))
    (vectorPoint (D.vertex F.1 (F.2 3)))

variable {D}

/-- **The ratio of the directions at a flag is the official shape parameter of its edge, times the
square of the ratio of the lengths that the horospheres cut off**, for all ideal tetrahedra whose
vertices do not lie on a circle. -/
theorem flagRatio_eq {F : Canon.IdealGluing.Flag ι} (h : IsIndependent (D.vertex F.1)) :
    D.flagRatio F = ((‖vecDet (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 2))‖ ^ 2 /
      ‖vecDet (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 3))‖ ^ 2 : ℝ) : ℂ) * flagShape D F := by
  have hd : ∀ j k, j ≠ k → vecDet (D.vertex F.1 (F.2 j)) (D.vertex F.1 (F.2 k)) ≠ 0 :=
    fun j k hjk => vecDet_ne_zero h (F.2.injective.ne hjk)
  rw [flagShape,
    VolumeConjecture.shapeParameter_vectorPoint (v := fun j => D.vertex F.1 (F.2 j)) hd,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact direction_div (hd 1 2 (by decide)) (hd 1 3 (by decide))

/-- The factor in the comparison of the ratio of the directions with the shape parameter is
positive, so both have one argument. -/
theorem arg_flagRatio {F : Canon.IdealGluing.Flag ι} (h : IsIndependent (D.vertex F.1)) :
    (D.flagRatio F).arg = (flagShape D F).arg := by
  have hd : ∀ j k, j ≠ k → 0 < ‖vecDet (D.vertex F.1 (F.2 j)) (D.vertex F.1 (F.2 k))‖ :=
    fun j k hjk => norm_pos_iff.2 (vecDet_ne_zero h (F.2.injective.ne hjk))
  rw [flagRatio_eq h]
  exact Complex.arg_real_mul _ (div_pos (pow_pos (hd 1 2 (by decide)) 2)
    (pow_pos (hd 1 3 (by decide)) 2))

/-- The shape parameter of an edge is not zero. -/
theorem flagShape_ne_zero {F : Canon.IdealGluing.Flag ι} (h : IsIndependent (D.vertex F.1)) :
    flagShape D F ≠ 0 := by
  have hd : ∀ j k, j ≠ k → vecDet (D.vertex F.1 (F.2 j)) (D.vertex F.1 (F.2 k)) ≠ 0 :=
    fun j k hjk => vecDet_ne_zero h (F.2.injective.ne hjk)
  rw [flagShape,
    VolumeConjecture.shapeParameter_vectorPoint (v := fun j => D.vertex F.1 (F.2 j)) hd]
  exact div_ne_zero (mul_ne_zero (hd 0 2 (by decide)) (hd 1 3 (by decide)))
    (mul_ne_zero (hd 1 2 (by decide)) (hd 0 3 (by decide)))

/-- The ratio of the directions at a flag is equal to the official shape parameter of its edge
exactly if the second end of the edge has the same distance from the two other vertices, measured
between the horospheres. -/
theorem flagRatio_eq_shapeParameter_iff {F : Canon.IdealGluing.Flag ι}
    (h : IsIndependent (D.vertex F.1)) : D.flagRatio F = flagShape D F ↔
      ‖vecDet (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 2))‖ =
        ‖vecDet (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 3))‖ := by
  have hd : 0 < ‖vecDet (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 3))‖ :=
    norm_pos_iff.2 (vecDet_ne_zero h (F.2.injective.ne (by decide)))
  rw [flagRatio_eq h, mul_eq_right₀ (flagShape_ne_zero h), ← Complex.ofReal_one,
    Complex.ofReal_inj, div_eq_one_iff_eq (pow_pos hd 2).ne',
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

end Published2.Links.IdealGluing

end
