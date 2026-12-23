import Canon.InfinityCat.FinPointedSmash
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor

/-!
# Smash products of inert maps

## Main results

* `FurtherNotions.SingleCube.isInert_smash`.
-/

universe u

open CategoryTheory InfinityCat

namespace FurtherNotions.SingleCube

/-- The smash product of two inert maps is inert. -/
theorem isInert_smash {a b : FinPtd.{u} × FinPtd.{u}} (f : a ⟶ b) (h₁ : FinPtd.IsInert f.1)
    (h₂ : FinPtd.IsInert f.2) : FinPtd.IsInert (FinPtd.smash.map f) := by
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨i, hi, hiu⟩ := h₁ x
  obtain ⟨j, hj, hju⟩ := h₂ y
  refine ⟨finProdFinEquiv (i, j), ?_, fun w hw => ?_⟩
  · change ((f.1 (finProdFinEquiv.symm _).1).bind fun x => (f.2 (finProdFinEquiv.symm _).2).map
      fun y => finProdFinEquiv (x, y)) = _
    rw [Equiv.symm_apply_apply, hi, hj]
    rfl
  · obtain ⟨x', hx', hw'⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨y', hy', hxy⟩ := Option.map_eq_some_iff.1 hw'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hxy)
    rw [← hiu _ hx', ← hju _ hy']
    exact (finProdFinEquiv.apply_symm_apply w).symm

end FurtherNotions.SingleCube
