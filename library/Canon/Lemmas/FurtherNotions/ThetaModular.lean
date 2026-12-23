/-
The argument of the theta functions in another basis of cycles.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.FurtherNotions.ModularPeriods
import Canon.Lemmas.FurtherNotions.ThetaCell

/-!
# The argument of the theta functions in another basis of cycles

Under a change of the symplectic basis of cycles the argument of the theta functions in the
non-perturbative kernels is multiplied by the factor of the Abel map, up to periods.  So the
quotients of theta functions change as modular transformations ask.

## Main results

* `TopologicalRecursion.exists_thetaArgument_changeOfCycles`: the argument in another basis.
-/

open Matrix SymplecticGroup FurtherNotions.ThetaCell
open scoped Real

noncomputable section

namespace TopologicalRecursion

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- The argument is `(b - τ a) / (2πiħ)` up to periods. -/
theorem exists_thetaArgument_eq (hτ : IsUnit (τ.map Complex.im).det) (a b : Fin g → ℂ) (ħ : ℂ) :
    ∃ m n : Fin g → ℤ, thetaArgument τ a b ħ = (2 * π * Complex.I * ħ)⁻¹ • (b - τ *ᵥ a) +
      cell τ (fun i => m i) fun i => n i := by
  obtain ⟨r, s, h⟩ := exists_eq_cell hτ ((2 * π * Complex.I * ħ)⁻¹ • (b - τ *ᵥ a))
  obtain ⟨h1, h2⟩ := coordinates_cell hτ r s
  refine ⟨fun i => -⌊r i⌋, fun i => -⌊s i⌋, ?_⟩
  have h3 := congrFun h2
  rw [h, cell_add]
  simp only [thetaArgument, h, h1, h3]
  show cell τ (fun i => Int.fract (r i)) (fun i => Int.fract (s i)) = _
  congr 1 <;> funext i <;> simp [Int.fract, sub_eq_add_neg]

/-- **In another basis of cycles** the argument of the theta functions is multiplied by the factor
of the Abel map, up to periods. -/
theorem exists_thetaArgument_changeOfCycles (M : symplecticGroup (Fin g) ℤ) (hτ : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef) (a b : Fin g → ℂ) (ħ : ℂ) :
    ∃ m n : Fin g → ℤ, thetaArgument (modularPeriodMatrix τ M)
        (fun i => changeOfCycles M (Sum.elim a b) (Sum.inl i))
        (fun i => changeOfCycles M (Sum.elim a b) (Sum.inr i)) ħ =
      abelFactor τ M *ᵥ thetaArgument τ a b ħ +
        cell (modularPeriodMatrix τ M) (fun i => m i) fun i => n i := by
  have hu := (isUnit_iff_isUnit_det _).1 hp.isUnit
  have hu' := (isUnit_iff_isUnit_det _).1 (posDef_modularPeriodMatrix M hτ hp).isUnit
  obtain ⟨m, n, h⟩ := exists_thetaArgument_eq hu a b ħ
  obtain ⟨m', n', h'⟩ := exists_thetaArgument_eq hu'
    (fun i => changeOfCycles M (Sum.elim a b) (Sum.inl i))
    (fun i => changeOfCycles M (Sum.elim a b) (Sum.inr i)) ħ
  let k : Fin g ⊕ Fin g → ℤ := changeOfCycles M (Sum.elim n m)
  have hc : abelFactor τ M *ᵥ cell τ (fun i => m i) (fun i => n i) =
      cell (modularPeriodMatrix τ M) (fun i => k (Sum.inr i)) fun i => k (Sum.inl i) := by
    have e : ∀ j, changeOfCycles M (Sum.elim (fun i => (n i : ℂ)) fun i => (m i : ℂ)) j = k j := by
      rintro (j | j) <;> simp [k, changeOfCycles]
    simp only [cell, Complex.ofReal_intCast, ← e]
    exact abelFactor_mulVec M hτ hp (fun i => (n i : ℂ)) fun i => (m i : ℂ)
  refine ⟨fun i => m' i - k (Sum.inr i), fun i => n' i - k (Sum.inl i), ?_⟩
  rw [h, h', mulVec_add, mulVec_smul, abelFactor_mulVec M hτ hp, hc, add_assoc, cell_add]
  congr 2 <;> funext i <;> simp

end TopologicalRecursion

end
