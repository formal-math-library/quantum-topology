/-
The reflection of the time of a link cobordism.
-/
import Canon.Knot.Cobordism
import Canon.Lemmas.Knot.Cobordism.Charts

/-!
# The reflection of the time

The reflection `(x, t) ↦ (x, 1 - t)` of `F × ℝ` carries a parametrized piece of an oriented
surface of `ℝ³ × ℝ` to one of the reflected surface.

## Main definitions

* `Knot.timeFlip`: the reflection `(x, t) ↦ (x, 1 - t)` of `F × ℝ`.

## Main results

* `Knot.IsPositiveChart.timeFlip`: positive parametrizations are carried to positive
  parametrizations, their two parameters exchanged.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

section TimeFlip

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The reflection of the time, `(x, t) ↦ (x, 1 - t)`, of `F × ℝ`. -/
def timeFlip : (F × ℝ) ≃ₜ (F × ℝ) := timeAffine (-1) 1 (by norm_num)

omit [NormedSpace ℝ F] in
/-- The reflection of the time sends `(x, t)` to `(x, 1 - t)`. -/
theorem timeFlip_apply (p : F × ℝ) : timeFlip p = (p.1, 1 - p.2) := by
  refine Prod.ext rfl ?_
  show -1 * p.2 + 1 = 1 - p.2
  ring

omit [NormedSpace ℝ F] in
/-- The reflection of the time is an involution. -/
theorem timeFlip_timeFlip (p : F × ℝ) : timeFlip (timeFlip p) = p := by
  rw [timeFlip_apply, timeFlip_apply]
  exact Prod.ext rfl (sub_sub_cancel 1 p.2)

/-- The reflection of the time is smooth. -/
theorem contDiff_timeFlip : ContDiff ℝ ∞ (timeFlip (F := F)) := contDiff_timeAffine _ _ _

/-- The derivative of the reflection of the time. -/
theorem fderiv_timeFlip (p : F × ℝ) : fderiv ℝ (timeFlip (F := F)) p = timeScale (-1) :=
  fderiv_timeAffine _ _ _ p

omit [NormedSpace ℝ F] in
/-- The image of a set under the reflection of the time is its preimage. -/
theorem image_timeFlip (C : Set (F × ℝ)) : timeFlip '' C = {p | (p.1, 1 - p.2) ∈ C} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h : ((timeFlip q).1, 1 - (timeFlip q).2) = q := by
      rw [← timeFlip_apply, timeFlip_timeFlip]
    show ((timeFlip q).1, 1 - (timeFlip q).2) ∈ C
    rw [h]
    exact hq
  · intro hp
    exact ⟨(p.1, 1 - p.2), hp, by rw [← timeFlip_apply, timeFlip_timeFlip]⟩

end TimeFlip

/-- The exterior product of a pair of forms rescaled by `-1`, on two vectors whose times are
reversed, is the exterior product of the pair with the opposite first form. -/
theorem wedge_rescaleCoframe_neg_one
    (ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ))
    (u w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    wedge (rescaleCoframe (-1) ab) (timeScale (-1) u) (timeScale (-1) w) =
      wedge (-ab.1, ab.2) u w := by
  rw [wedge_rescaleCoframe, timeScale_timeScale, timeScale_timeScale]
  norm_num [timeScale_one, wedge_apply]
  ring

/-- A positive parametrization of a surface of `ℝ³ × ℝ`, followed by the reflection of the time
and with its two parameters exchanged, is a positive parametrization of the reflected surface
for the pair of forms of the reversed cobordism. -/
theorem IsPositiveChart.timeFlip {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (h : IsPositiveChart C c V φ) :
    IsPositiveChart {p | (p.1, 1 - p.2) ∈ C}
      (fun p => rescaleCoframe (-1) (c (p.1, 1 - p.2))) (Prod.swap ⁻¹' V)
      (Knot.timeFlip ∘ φ ∘ Prod.swap) := by
  have h1 : IsPositiveChart C (fun p => (-(c p).1, (c p).2)) (Prod.swap ⁻¹' V)
      (φ ∘ Prod.swap) := by
    refine h.comp_swap fun q hq => ?_
    have h2 := h.wedge_pos hq
    rw [wedge_apply] at h2 ⊢
    simp only [neg_apply]
    linarith
  have h2 := h1.comp_homeomorph Knot.timeFlip contDiff_timeFlip
    (c' := fun p => rescaleCoframe (-1) (c (p.1, 1 - p.2))) fun q hq => ?_
  · rw [image_timeFlip] at h2
    exact h2
  · have h4 : ((Knot.timeFlip ((φ ∘ Prod.swap) q)).1, 1 - (Knot.timeFlip ((φ ∘ Prod.swap) q)).2) =
        (φ ∘ Prod.swap) q := by
      rw [← timeFlip_apply, timeFlip_timeFlip]
    rw [fderiv_timeFlip, h4, wedge_rescaleCoframe_neg_one]
    exact h1.wedge_pos hq

end Knot
