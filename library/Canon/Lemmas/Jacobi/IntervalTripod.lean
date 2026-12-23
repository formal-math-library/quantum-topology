import Canon.Lemmas.Jacobi.TwoChords
import Canon.Jacobi.TangleLift

/-!
# The tripod on an interval

Closing an oriented interval to the Wilson loop sends Jacobi diagrams on the interval to closed
diagrams. The tripod does not vanish on the loop, so it does not vanish on the interval either: a
diagram on an interval is not identified with the one whose legs are read backwards.
-/

namespace ComplementaryLemmas.IntervalTripod

open Jacobi Jacobi.TangleSpace Jacobi.SmallDiagram

/-- Closing an oriented interval to the Wilson loop respects the relations, so the tripod on an
interval is not zero. -/
theorem of_interval_tripod_ne_zero :
    of ℚ (fun _ : Unit => SiteKind.interval) tripod ≠ 0 := by
  let c : TangleSpace ℚ (fun _ : Unit => SiteKind.interval) →ₗ[ℚ] ClosedSpace ℚ :=
    lift (of ℚ fun _ => SiteKind.circle)
      (fun D E ⟨f, g, h₁, h₂⟩ => of_iso ⟨f, g, h₁, fun s => by
        have h : E.legs s = (D.legs s).map g := h₂ s
        exact h ▸ List.IsRotated.refl _⟩)
      (fun D v _ _ h => of_swapSlots D v h)
      (fun D _ _ hD h => of_ihx D hD h)
      (fun D _ _ _ _ _ hpq _ hl => of_stu D hpq (Or.inr rfl) hl)
      (fun _ _ _ h _ => by cases h)
  intro h
  have h' : of ℚ (fun _ : Unit => SiteKind.circle) tripod = 0 := by
    rw [← map_zero c, ← h]
    exact (lift_of _ _ _ _ _ _ _).symm
  rw [of_tripod_eq_sub] at h'
  exact of_parallelChords_sub_of_crossedChords_ne_zero ℚ h'

end ComplementaryLemmas.IntervalTripod
