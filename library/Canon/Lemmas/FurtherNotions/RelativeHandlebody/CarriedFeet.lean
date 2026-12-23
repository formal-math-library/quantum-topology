/-
Maps of space that carry the feet of 1-handles to feet.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Front

/-!
# Carried feet

A map of space carries the feet of a 1-handle to those of another one when it carries the balls to
the balls, with their parametrisations.

## Main definitions

* `FurtherNotions.RelativeHandlebody.CarriesFeet`

## Main results

* `FurtherNotions.RelativeHandlebody.CarriesFeet.eq_iff_eq`: an injective map carries the feet of
  different handles to those of different handles.
-/

open Set Function Metric

namespace FurtherNotions.RelativeHandlebody

/-- The map `f` of space carries the feet of the handle `φ` to those of `φ'`. -/
def CarriesFeet (f : Space → Space) (φ φ' : AttachingMap) : Prop :=
  ∀ b, EqOn (φ' b) (f ∘ φ b) (closedBall 0 2)

/-- Handles are equal exactly when the carried handles are. -/
theorem CarriesFeet.eq_iff_eq {f : Space → Space} (hf : Injective f) {A B : Set AttachingMap}
    (hA : IsFeet A) (hB : IsFeet B) {φ φ' ψ ψ' : AttachingMap} (hφ : φ ∈ A) (hφ' : φ' ∈ B)
    (h : CarriesFeet f φ φ') (hψ : ψ ∈ A) (hψ' : ψ' ∈ B) (h' : CarriesFeet f ψ ψ') :
    φ' = ψ' ↔ φ = ψ := by
  have h0 := mem_closedBall_self (x := (0 : Space)) (zero_le_two (α := ℝ))
  constructor
  · rintro rfl
    exact (hA.injective φ hφ ψ hψ true true 0 h0 0 h0
      (hf ((h true h0).symm.trans (h' true h0)))).1
  · rintro rfl
    exact (hB.injective φ' hφ' ψ' hψ' true true 0 h0 0 h0
      ((h true h0).trans (h' true h0).symm)).1

end FurtherNotions.RelativeHandlebody
