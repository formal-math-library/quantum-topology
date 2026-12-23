/-
The sign of the circles of a Heegaard diagram when upper circles are renumbered and run backwards.
-/
import Canon.Lemmas.Hennings.SignOrder.Moves

/-!
# The sign after changes of the upper circles

## Main results

* `AdditionalLemmas.SignOrder.pairSign_reverse_perm`: the upper circles in another order, some of them
  run backwards.
-/

open Kuperberg AdditionalLemmas.Hennings
open scoped Manifold ContDiff

namespace AdditionalLemmas.SignOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g c : ℕ} {H₁ H₂ : Set M} {α β β' : Fin g → Circle → M}
  {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}

/-- **The sign after a change of the numbers and the directions of the upper circles.** -/
theorem pairSign_reverse_perm (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (ρ : Equiv.Perm (Fin g)) (r : Fin g → Prop) [DecidablePred r]
    (hβ' : ∀ j, TurnAlike (H₁ ∩ H₂) (β' j) (if r j then fun w => β (ρ j) w⁻¹ else β (ρ j))) :
    pairSign o H₁ H₂ α β' =
      (∏ j, if r j then -1 else 1) * (Equiv.Perm.sign ρ * pairSign o H₁ H₂ α β) := by
  have h1 := pairSign_rearranged h 1 ρ 1 fun j => if r j then -1 else 1
  simp only [Equiv.Perm.sign_one, Pi.one_apply, Finset.prod_const_one, one_mul, Units.val_one,
    zpow_one, Equiv.Perm.one_apply] at h1
  rw [← mul_assoc, mul_comm (∏ j, _), ← h1]
  refine pairSign_congr (fun i => .refl _ _) fun j => ?_
  convert hβ' j using 2
  split_ifs <;> simp

end AdditionalLemmas.SignOrder
