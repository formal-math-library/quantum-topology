import Canon.Other.Proofs.Lemmas.Manifold.SquareAlexander
import Canon.Published2.AlexanderTrick

/-!
# The Alexander isotopy of the smooth disc

`Canon.SmoothDisc.shrink χ t` is a map of the plane, for a homeomorphism `χ` of the closed unit disc
of the plane. The official notion is the Alexander isotopy `Published2.AlexanderTrick.isotopy`.

## Main definitions

* `Published2.Links.AlexanderTrick.official`: a homeomorphism of the disc that fixes the circle, as
  an official one.

## Main results

* `Published2.Links.AlexanderTrick.shrink_eq_isotopy`: at the times of the unit interval `shrink` is
  the Alexander isotopy on the disc, and the identity outside it.
-/

open Metric

namespace Published2.Links.AlexanderTrick

open Published2.AlexanderTrick

/-- A homeomorphism of the closed unit disc of the plane that fixes the circle pointwise, as an
element of the official group of these homeomorphisms. -/
def official (χ : Canon.SmoothDisc ≃ₜ Canon.SmoothDisc) (hχ : ∀ z, ‖z.val‖ = 1 → χ z = z) :
    Homeomorph.fixing {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1} :=
  let e : Canon.SmoothDisc ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Homeomorph.setCongr (Set.ext fun _ => mem_closedBall_zero_iff.symm)
  ⟨(e.symm.trans χ).trans e, fun x hx => Subtype.ext (congrArg (fun z => z.val) (hχ (e.symm x) hx))⟩

open Classical in
/-- **The Alexander isotopy of the disc.** For a homeomorphism of the closed unit disc of the plane
that fixes the circle, the two isotopies agree at all times in all points of the disc, and the one
on the plane rests outside the disc. -/
theorem shrink_eq_isotopy (χ : Canon.SmoothDisc ≃ₜ Canon.SmoothDisc)
    (hχ : ∀ z, ‖z.val‖ = 1 → χ z = z) (t : unitInterval) (v : EuclideanSpace ℝ (Fin 2)) :
    Canon.SmoothDisc.shrink χ t v =
      if hv : v ∈ closedBall 0 1 then
        ((isotopy (official χ hχ) t).1 ⟨v, hv⟩ : EuclideanSpace ℝ (Fin 2)) else v := by
  split_ifs with hv
  · exact (coe_isotopy_apply (official χ hχ) t ⟨v, hv⟩).symm
  · rw [mem_closedBall_zero_iff, not_le] at hv
    exact Canon.SmoothDisc.shrink_eq_self hχ t.2.1 (t.2.2.trans hv.le)

end Published2.Links.AlexanderTrick
