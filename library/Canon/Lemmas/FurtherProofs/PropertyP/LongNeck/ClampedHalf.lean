/-
The map which pushes the neck of a half back to a time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FreeUnion

/-!
# The neck of a half is pushed back

The map `FurtherProofs.PropertyP.TwistedHalf.pushNeck` commutes with the action, and it cuts off
the time on the neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.pushNeck_smul`
* `FurtherProofs.PropertyP.TwistedHalf.neckTime_pushNeck`
-/

open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  (L : TwistedHalf f A c) {r : ℝ}

/-- The time on the neck is cut off. -/
theorem neckTime_pushNeck (hr : 0 < r) (x : L.toPiece) :
    L.neckTime (L.pushNeck r x) = min (L.neckTime x) r := by
  rcases le_or_gt (L.neckTime x) r with h | h
  · rw [L.pushNeck_of_le h, min_eq_left h]
  · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x (hr.trans h)
    rw [← hy, L.pushNeck_neck hr h.le, L.isProductEnd.height (r, y) hr,
      L.isProductEnd.height _ (hr.trans h), min_eq_right h.le]

theorem pushNeck_smul (hr : 0 < r) (g : Fin 2 → ℤˣ) (x : L.toPiece) :
    L.pushNeck r (g • x) = g • L.pushNeck r x := by
  rcases le_or_gt (L.neckTime x) r with h | h
  · rw [L.pushNeck_of_le h, L.pushNeck_of_le ((L.isNeckTimeFunction.smul g x).trans_le h)]
  · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x (hr.trans h)
    rw [← hy, ← L.isProductEnd.smul g _ y (hr.trans h), L.pushNeck_neck hr h.le,
      L.pushNeck_neck hr h.le, L.isProductEnd.smul g r y hr]

end FurtherProofs.PropertyP.TwistedHalf
