/-
Automorphisms of the group of two characters modulo two and the quaternions of the twist.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Automorphisms as conjugations

The quaternions `1`, `i`, `j`, `k` are up to sign a representation of the group of order four, and
every automorphism of the group is given on them by conjugation with a unit quaternion.

## Main definitions

* `FurtherProofs.PropertyP.IsLabelTurn σ w ε`: conjugation by `w` is the automorphism `σ`.

## Main results

* `FurtherProofs.PropertyP.exists_isLabelTurn`: every automorphism is a conjugation.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- Conjugation by the unit quaternion `w` acts on the quaternions of the twist as the automorphism
`σ` does, up to the signs `ε`. -/
structure IsLabelTurn (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)) (w : ℍ[ℝ]) (ε : (Fin 2 → ℤˣ) → ℝ) :
    Prop where
  norm_eq_one : ‖w‖ = 1
  mul_self (g : Fin 2 → ℤˣ) : ε g * ε g = 1
  mul_eq (g : Fin 2 → ℤˣ) : pairTwist g * w = ε g • (w * pairTwist (σ g))

/-- The quaternions of two elements. -/
private theorem isUnitPair_of_ne {g h : Fin 2 → ℤˣ} (hg : g ≠ 1) (hh : h ≠ 1) (hgh : g ≠ h) :
    IsUnitPair ![pairTwist g, pairTwist h] := by
  have h1 : ∀ g : Fin 2 → ℤˣ, g ≠ 1 → g = ![-1, 1] ∨ g = ![1, -1] ∨ g = ![-1, -1] := by decide
  have h2 : ∀ x, unitI * (unitI * x) = -x := fun x => by
    rw [← mul_assoc, unitI_mul_self, neg_one_mul]
  have h3 : ∀ x, unitJ * (unitI * x) = -(unitI * (unitJ * x)) := fun x => by
    rw [← mul_assoc, unitJ_mul_unitI, neg_mul, mul_assoc]
  have h4 : ∀ g : Fin 2 → ℤˣ, g ≠ 1 → pairTwist g * pairTwist g = -1 := fun g hg => by
    rcases h1 g hg with rfl | rfl | rfl <;>
      simp [pairTwist, mul_assoc, unitI_mul_self, unitJ_mul_self, h3]
  refine ⟨Fin.forall_fin_two.2 ⟨h4 g hg, h4 h hh⟩, ?_⟩
  rcases h1 g hg with rfl | rfl | rfl <;> rcases h1 h hh with rfl | rfl | rfl <;>
    simp [pairTwist, mul_assoc, unitJ_mul_self, unitJ_mul_unitI, h2, h3] at hgh ⊢

/-- **Every automorphism is a conjugation.** -/
theorem exists_isLabelTurn (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)) : ∃ w ε, IsLabelTurn σ w ε := by
  have h1 : ∀ g : Fin 2 → ℤˣ, g ≠ 1 → σ g ≠ 1 := fun g => mt (map_eq_one_iff σ σ.injective).1
  obtain ⟨w, hw, h2⟩ := (isUnitPair_of_ne (g := ![-1, 1]) (h := ![1, -1]) (by decide) (by decide)
    (by decide)).exists_conj_eq (isUnitPair_of_ne (h1 ![-1, 1] (by decide))
      (h1 ![1, -1] (by decide)) (σ.injective.ne (by decide)))
  have h3 := h2 0
  have h4 := h2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3 h4
  have h5 : ∀ g, pairTwist g * w = w * pairTwist (σ g) ∨
      pairTwist g * w = -(w * pairTwist (σ g)) := fun g => by
    have h5 : ∀ g : Fin 2 → ℤˣ, g = 1 ∨ g = ![-1, 1] ∨ g = ![1, -1] ∨ g = ![-1, 1] * ![1, -1] := by
      decide
    rcases h5 g with rfl | rfl | rfl | rfl
    · left
      simp [pairTwist]
    · exact .inl h3
    · exact .inl h4
    · have h6 : pairTwist ![-1, 1] * pairTwist ![1, -1] * w =
          w * (pairTwist (σ ![-1, 1]) * pairTwist (σ ![1, -1])) := by
        rw [mul_assoc, h4, ← mul_assoc, h3, mul_assoc]
      rw [map_mul]
      rcases pairTwist_mul (σ ![-1, 1]) (σ ![1, -1]) with h7 | h7 <;>
        rcases pairTwist_mul ![-1, 1] ![1, -1] with h8 | h8 <;> rw [h7, h8] <;> simp [h6]
  classical
  refine ⟨w, fun g => if pairTwist g * w = w * pairTwist (σ g) then 1 else -1, hw, fun g => ?_,
    fun g => ?_⟩ <;> split_ifs with h6
  · exact one_mul 1
  · norm_num
  · rw [one_smul, h6]
  · rw [neg_one_smul, (h5 g).resolve_left h6]

end FurtherProofs.PropertyP
