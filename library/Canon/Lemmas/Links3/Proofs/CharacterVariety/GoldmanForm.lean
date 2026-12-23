import Canon.Other.Proofs.Lemmas.CharacterVariety.GoldmanForm
import Canon.SU2Rep.SymplecticVolume

/-!
# Goldman's pairing of cocycles of a surface group

Some proofs evaluate the cup product of two cocycles of a surface group, with values in `su(2)`, on
a chain of the bar complex made of the partial products of the commutators of the generators.  The
official pairing uses the chain of the Fox derivatives of the relation.  The two chains differ by a
boundary and by chains on which a cup product of cocycles vanishes, so the two pairings agree.

## Main results

* `Published3.Links.goldmanForm_eq_goldmanPairing`: the two pairings of cocycles are equal.
-/

open Canon.CharacterVariety Matrix
open scoped commutatorElement

namespace Published3.Links

variable {Γ : Type*} [Group Γ] {g : ℕ}

/-- A normalised two-cocycle has the same value on the two chains of a commutator `⁅x, y⁆` that
comes after the product `P`. -/
theorem cocycle_commutator {c : Γ → Γ → ℝ} (h : ∀ x y z, c (x * y) z + c x y = c y z + c x (y * z))
    (h₁ : ∀ x, c x 1 = 0) (P x y : Γ) :
    c x y + c (x * y) x⁻¹ - c x x⁻¹ + c (x * y * x⁻¹) y⁻¹ - c y y⁻¹ + c P ⁅x, y⁆ =
      c P x - c (P * x * y * x⁻¹) x + c (P * x) y - c (P * (x * y * x⁻¹ * y⁻¹)) y := by
  have e₁ := h P x (y * (x⁻¹ * y⁻¹))
  have e₂ := h (P * x) y (x⁻¹ * y⁻¹)
  have e₃ := h (P * x * y) x⁻¹ y⁻¹
  have e₄ := h x y (x⁻¹ * y⁻¹)
  have e₅ := h (x * y) x⁻¹ y⁻¹
  have e₆ := h (P * x * y * x⁻¹) x x⁻¹
  have e₇ := h (P * (x * y * x⁻¹ * y⁻¹)) y y⁻¹
  rw [inv_mul_cancel_right, mul_inv_cancel, h₁] at e₆
  rw [mul_inv_cancel, h₁, mul_assoc P, inv_mul_cancel_right] at e₇
  rw [commutatorElement_def]
  simp only [mul_assoc] at *
  linarith

/-- The cup product of two cocycles is a two-cocycle. -/
theorem adjointCup_cocycle {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : IsAdjointCocycle ρ u) (hv : IsAdjointCocycle ρ v)
    (x y z : Γ) : adjointCup ρ u v (x * y, z) + adjointCup ρ u v (x, y) =
      adjointCup ρ u v (y, z) + adjointCup ρ u v (x, y * z) := by
  simp only [adjointCup_eq, hu x y, hv y z, adjointMap_mul, adjointMap_add, traceForm_add_left,
    traceForm_add_right, traceForm_adjointMap]
  ring

/-- **Goldman's pairing.** For standard generators of a surface group and two cocycles with values
in `su(2)`, the form used in the proofs is the official pairing. -/
theorem goldmanForm_eq_goldmanPairing {a b : Fin g → Γ} (hab : SU2Rep.IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : SU2Rep.cocycles ρ) :
    goldmanForm a b ρ u v = SU2Rep.goldmanPairing hab ρ u v := by
  have hu : IsAdjointCocycle ρ u := u.2.2
  have hv : IsAdjointCocycle ρ v := v.2.2
  let F : (Γ × Γ →₀ ℤ) →+ ℝ := Finsupp.liftAddHom fun q =>
    (AddMonoidHom.mulRight (adjointCup ρ u v q)).comp (Int.castAddHom ℝ)
  have hF : ∀ q, F (Finsupp.single q 1) = adjointCup ρ u v q := fun q => by simp [F]
  change F (fundamentalChain a b) = _
  rw [fundamentalChain, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_sub, hF]
  exact cocycle_commutator (c := fun x y => adjointCup ρ u v (x, y)) (adjointCup_cocycle hu hv)
    (fun x => by simp [adjointCup, hv.map_one]) _ _ _

end Published3.Links
