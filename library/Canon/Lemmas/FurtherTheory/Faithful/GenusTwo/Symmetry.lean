/-
Symmetries of the quadruples of representations of a surface group of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuadChart

/-!
# Symmetries of quadruples

The equation `[a₀, b₀] [a₁, b₁] = 1` for unit quaternions is preserved when signs are changed, when
the two handles are exchanged, and when the two members of both handles are.

## Main definitions

* `FurtherTheory.Faithful.Tip.shift`

## Main results

* `FurtherTheory.Faithful.Tip.isSymmetry_shift`
-/

open Quaternion

noncomputable section

namespace FurtherTheory.Faithful.Tip

variable {ε : Fin 2 × Fin 2 → ℝ} (hε : ∀ x, ε x * ε x = 1) (x₀ : Fin 2 × Fin 2)

theorem add_add_self (x x₀ : Fin 2 × Fin 2) : x + x₀ + x₀ = x := by
  revert x x₀
  decide

/-- The generators are shifted and multiplied by signs. -/
def shift : Quadruple ≃L[ℝ] Quadruple := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun a x => ε x • a (x + x₀)
    invFun := fun a x => ε (x + x₀) • a (x + x₀)
    map_add' := fun a b => funext fun x => smul_add _ _ _
    map_smul' := fun c a => funext fun x => smul_comm (ε x) c (a (x + x₀))
    left_inv := fun a => funext fun x => by simp only [smul_smul, hε, one_smul, add_add_self]
    right_inv := fun a => funext fun x => by
      simp only [smul_smul, hε, one_smul, add_add_self] }

theorem shift_apply (a : Quadruple) (x : Fin 2 × Fin 2) : shift hε x₀ a x = ε x • a (x + x₀) := rfl

/-- The commutator of two unit quaternions. -/
def comm (p q : ℍ[ℝ]) : ℍ[ℝ] := p * q * star p * star q

theorem comm_smul_smul {c d : ℝ} (hc : c * c = 1) (hd : d * d = 1) (p q : ℍ[ℝ]) :
    comm (c • p) (d • q) = comm p q := by
  simp only [comm, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show d * (c * (d * c)) = 1 by linear_combination d * d * hc + hd, one_smul]

theorem comm_swap (p q : ℍ[ℝ]) : comm q p = star (comm p q) := by
  simp only [comm, star_mul, star_star, mul_assoc]

theorem isSymmetry_shift : IsSymmetry (shift hε x₀) where
  isUnitary_iff := fun a => by
    have h1 : ∀ x, ‖shift hε x₀ a x‖ = ‖a (x + x₀)‖ := fun x => by
      rw [shift_apply, norm_smul, Real.norm_eq_abs, show |ε x| = 1 by
        rcases mul_self_eq_one_iff.1 (hε x) with h | h <;> simp [h], one_mul]
    refine ⟨fun h x => ?_, fun h x => by rw [h1, h]⟩
    rw [← add_add_self x x₀, ← h1, h]
  relator_iff := fun a ha => by
    have h1 : relator (shift hε x₀ a) = comm (a ((0, 0) + x₀)) (a ((0, 1) + x₀)) *
        comm (a ((1, 0) + x₀)) (a ((1, 1) + x₀)) :=
      congrArg₂ (· * ·) (comm_smul_smul (hε _) (hε _) _ _) (comm_smul_smul (hε _) (hε _) _ _)
    have h2 : relator a = comm (a (0, 0)) (a (0, 1)) * comm (a (1, 0)) (a (1, 1)) := rfl
    rw [h1, h2]
    obtain ⟨i, j⟩ := x₀
    fin_cases i <;> fin_cases j
    · rfl
    · show comm (a (0, 1)) (a (0, 0)) * comm (a (1, 1)) (a (1, 0)) = 1 ↔ _
      rw [comm_swap, comm_swap (a (1, 0)), ← star_mul, star_injective.eq_iff' (star_one _),
        mul_eq_one_comm]
    · exact mul_eq_one_comm
    · show comm (a (1, 1)) (a (1, 0)) * comm (a (0, 1)) (a (0, 0)) = 1 ↔ _
      rw [comm_swap, comm_swap (a (0, 0)), ← star_mul, star_injective.eq_iff' (star_one _)]
  conjQuad := fun k a => funext fun x => by
    rw [shift_apply, conjQuad, conjQuad, shift_apply, mul_smul_comm, smul_mul_assoc]
  isCommuting_iff := fun a => by
    refine ⟨fun h x y => ?_, fun h x y =>
      ((h (x + x₀) (y + x₀)).smul_left (ε x)).smul_right (ε y)⟩
    have h1 := ((h (x + x₀) (y + x₀)).smul_left (ε (x + x₀))).smul_right (ε (y + x₀))
    simpa only [shift_apply, smul_smul, hε, one_smul, add_add_self] using h1

end FurtherTheory.Faithful.Tip

end
