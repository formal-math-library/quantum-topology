/-
The fibres of the adjoint quotient as a tame family.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Family
import Canon.Lemmas.FurtherProofs.SeidelSmith.BoundedCriticalPoints

/-!
# The fibres of the slice form a tame family

Over the tuples of distinct points the fibres of the adjoint quotient on the slice have parallel
transport along all paths.

## Main results

* `SeidelSmith.Transport.isTameFamily_fibreEquation`
-/

open Function Set FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ}

namespace Transport

/-- The fibres of the slice are the members of a family. -/
theorem level_fibreEquation (hn : 1 ≤ n) (μ : Fin (2 * n) → ℂ) :
    level (fibreEquation n) μ = fibre n μ :=
  Set.ext fun y => (mem_fibre_iff_fibreEquation hn μ y).symm

/-- **The fibres of the slice form a tame family** over the tuples of distinct points. -/
theorem isTameFamily_fibreEquation (hn : 1 ≤ n) :
    IsTameFamily (fibreEquation n) {μ | Injective μ} where
  isOpen := by
    have h : {μ : Fin (2 * n) → ℂ | Injective μ} = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {μ | μ i ≠ μ j} := by
      ext μ
      simp [Injective, not_imp_not]
    rw [h]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  contDiff := (contDiff_fibreEquation n).restrict_scalars ℝ |>.of_le le_top
  differentiable μ := ((contDiff_fibreEquation n).comp (contDiff_prodMk_right μ)).differentiable
    (by simp)
  surjective μ hμ y hy := surjective_fderiv_fibreEquation hn hμ hy
  exists_lift K _ hK := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := exists_lift_fibreEquation hn R
    refine ⟨C, fun μ hμ y hy w => ?_⟩
    obtain ⟨v, hv, hv'⟩ := hC μ (hR μ hμ) y hy w
    rw [((contDiff_fibreEquation n).differentiable (by simp) (μ, y)).fderiv_restrictScalars ℝ]
    exact ⟨v, hv, hv'⟩
  exists_bound K _ hK := by
    have h := exists_norm_le_fibreEquation hn hK
    exact h

end Transport

/-- The fibre does not depend on the order of the points. -/
theorem fibre_comp_perm (μ : Fin (2 * n) → ℂ) (e : Equiv.Perm (Fin (2 * n))) :
    fibre n (μ ∘ e) = fibre n μ := by
  have h : ∑ j, μ (e j) = ∑ j, μ j := Equiv.sum_comp e μ
  ext y
  simp only [fibre, Set.mem_ofPred_eq, comp_apply, h]
  rw [Equiv.prod_comp e fun k => Polynomial.X - Polynomial.C (μ k - (∑ j, μ j) / (2 * (n : ℂ)))]

/-- The fibre depends only on the set of distinct points. -/
theorem fibre_eq_of_range_eq {μ ν : Fin (2 * n) → ℂ} (hμ : Injective μ) (hν : Injective ν)
    (h : range ν = range μ) : fibre n ν = fibre n μ := by
  obtain ⟨e, rfl⟩ : ∃ e : Equiv.Perm (Fin (2 * n)), ν = μ ∘ e :=
    ⟨(Equiv.ofInjective ν hν).trans ((Equiv.setCongr h).trans (Equiv.ofInjective μ hμ).symm),
      funext fun k =>
        (Equiv.apply_ofInjective_symm hμ (Equiv.setCongr h (Equiv.ofInjective ν hν k))).symm⟩
  exact fibre_comp_perm μ e

end SeidelSmith
