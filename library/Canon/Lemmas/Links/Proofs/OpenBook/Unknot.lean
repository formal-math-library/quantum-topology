import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Published.OpenBook.UnknotTrivialization

/-!
# The open book of the unknot, in two forms

The angular fibration of the complement of the unknot of the 3-sphere and its trivialization are
written in the library twice: once on the complement of the great circle `Knot.sphereUnknot`, and
once on the complement of the image of the round circle of `ℝ³` under the inverse stereographic
projection. The two complements are equal, and the maps on them are the same.

## Main results

* `Published.Links.OpenBook.complementEquiv`: the two complements are equal.
* `Published.Links.OpenBook.unknotProj`: the two fibrations agree.
* `Published.Links.OpenBook.unknotTrivialization`: the two trivializations agree.
-/

noncomputable section

open Metric

namespace Published.Links.OpenBook

/-- The image in the 3-sphere of the round circle of `ℝ³` is the great circle
`Knot.sphereUnknot`. -/
theorem carrier_unknot_toSphere : Knot.unknot.toSphere.carrier = Knot.sphereUnknot := by
  rw [Knot.OpenBook.carrier_unknot_toSphere]
  ext x
  exact Complex.ext_iff.trans (by simp [Knot.sphereUnknot])

/-- The complements of the two descriptions of the unknot are one subset of the 3-sphere. -/
def complementEquiv : ↥(Knot.unknot.toSphere.carrierᶜ) ≃ₜ ↥(Knot.sphereUnknotᶜ) :=
  Homeomorph.setCongr (congrArg _ carrier_unknot_toSphere)

/-- The fibration `Knot.OpenBook.unknotProj` is the angular fibration
`Published.OpenBook.unknotFibration` of the complement of the unknot. -/
theorem unknotProj (x : ↥(Knot.unknot.toSphere.carrierᶜ)) :
    Knot.OpenBook.unknotProj x = Published.OpenBook.unknotFibration (complementEquiv x) := by
  have h := Published.OpenBook.norm_mul_unknotFibration (complementEquiv x)
  have h0 := Published.OpenBook.snd_ne_zero (complementEquiv x)
  have hz : (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = Knot.OpenBook.z₂ x.1.1 := Complex.ext (by simp) (by simp)
  change ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ * (_ : ℂ) = ⟨x.1.1 2, x.1.1 3⟩ at h
  change (⟨x.1.1 2, x.1.1 3⟩ : ℂ) ≠ 0 at h0
  rw [hz] at h h0
  exact Circle.ext ((div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))).2
    (h.symm.trans (mul_comm _ _)))

/-- The trivialization `Knot.OpenBook.unknotTrivialization` is the trivialization
`Published.OpenBook.unknotTrivialization` of the angular fibration: they are defined over the same
part of the circle, which is all of it, and they and their inverses have the same values. -/
theorem unknotTrivialization :
    Knot.OpenBook.unknotTrivialization.baseSet = Published.OpenBook.unknotTrivialization.baseSet ∧
      (∀ x, Knot.OpenBook.unknotTrivialization x =
        Published.OpenBook.unknotTrivialization (complementEquiv x)) ∧
      ∀ p, complementEquiv (Knot.OpenBook.unknotTrivialization.toOpenPartialHomeomorph.symm p) =
        Published.OpenBook.unknotTrivialization.toOpenPartialHomeomorph.symm p := by
  have h : ∀ x, Knot.OpenBook.unknotTrivialization x =
      Published.OpenBook.unknotTrivialization (complementEquiv x) := fun x =>
    Prod.ext (unknotProj x) (Subtype.ext (Complex.ext (Knot.OpenBook.z₁_re _)
      (Knot.OpenBook.z₁_im _)))
  refine ⟨rfl, h, fun p => ?_⟩
  have hp := Knot.OpenBook.unknotTrivialization.toOpenPartialHomeomorph.right_inv
    (Knot.OpenBook.unknotTrivialization.mem_target.2 (Set.mem_univ p.1))
  exact (Published.OpenBook.unknotTrivialization.toOpenPartialHomeomorph.left_inv
    (Set.mem_univ _)).symm.trans (congrArg _ ((h _).symm.trans hp))

end Published.Links.OpenBook
