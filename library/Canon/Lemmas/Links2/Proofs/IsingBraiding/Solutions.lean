import Canon.Lemmas.Anyon.Ising.Sixteen
import Canon.Published2.IsingBraiding.Solutions

/-!
# The eight solutions for the Ising anyons

The proofs and the official text write the hexagon equations of the Ising anyons in different forms.
Both are solved by the same combinations of the parameters.

## Main results

* `Published2.Links.IsingBraiding.solutions_eq`
-/

open Complex Anyon.Ising
open scoped Real

namespace Published2.Links.IsingBraiding

variable {θ α κ : ℂ}

/-- The parameters of an official solution: two signs and a square root. -/
theorem mem_solutions_iff : (θ, α, κ) ∈ Published2.IsingBraiding.solutions ↔
    (α = 1 ∨ α = -1) ∧ (κ = 1 ∨ κ = -1) ∧ θ ^ 2 = κ * cexp (I * α * π / 4) := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := sqrt_two_mul_self
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := sqrt_two_ne_zero
  constructor
  · intro h
    have hα : α ^ 2 = 1 := by
      have := h.1.neg_right_sq
      simp only [kitaevR] at this
      linear_combination this + α ^ 2 * I_sq
    have hi : α⁻¹ = α := inv_eq_of_mul_eq_one_left (by rw [← sq, hα])
    have e1 := h.1.one_add_eq_vacuum
    have e2 := h.2.one_add_eq_vacuum
    simp only [kitaevR, inv_neg, mul_inv, hi, inv_I] at e1 e2
    have hn : 1 + I * α ≠ 0 := fun hn => by
      have : (1 + I * α) * (1 - I * α) = 2 := by linear_combination -α ^ 2 * I_sq + hα
      simp [hn] at this
    have hθ0 : θ ≠ 0 := fun h => hn (by simpa [h] using e2)
    have hκ0 : κ ≠ 0 := fun h => hn (by simpa [h] using e2)
    field_simp at e1 e2
    have hκ : κ ^ 2 = 1 := mul_left_cancel₀ hκ0 (by
      linear_combination -(√2 : ℝ) / 2 * e1 - κ ^ 3 / 2 * h2 - (1 - I * α) / 2 * e2 -
        κ * α ^ 2 / 2 * I_sq + κ / 2 * hα)
    refine ⟨sq_eq_one_iff.1 hα, sq_eq_one_iff.1 hκ, ?_⟩
    rw [cexp_quarter (sq_eq_one_iff.1 hα)]
    field_simp
    linear_combination -e2
  · rintro ⟨hα, hκ, hθ⟩
    rw [cexp_quarter hα] at hθ
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      have := I_sq
      field_simp at hθ
      grind
    have hI := I_sq
    field_simp at hθ
    obtain rfl | rfl := hα <;> obtain rfl | rfl := hκ <;> refine ⟨?_, ?_⟩ <;> constructor <;>
      simp only [kitaevR, inv_neg, mul_inv, inv_one, inv_I] <;> field_simp <;> grind

/-- The solutions of the pentagon and hexagon equations, `Anyon.Ising.solutions`, are the official
solutions of the equations for the braiding, `Published2.IsingBraiding.solutions`. -/
theorem solutions_eq : Anyon.Ising.solutions = Published2.IsingBraiding.solutions := by
  ext ⟨θ, α, κ⟩
  exact Anyon.Ising.mem_solutions_iff.trans mem_solutions_iff.symm

end Published2.Links.IsingBraiding
