/-
The smooth fibres of the adjoint quotient on the slice.
-/
import Canon.Bordism.Higher.Submanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularValues
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The smooth fibres

Over a configuration of distinct points the fibre of the adjoint quotient on the slice is a closed
submanifold of complex dimension `2 n`.

## Main results

* `FurtherProofs.SeidelSmith.isSubmanifold_fibre`
* `FurtherProofs.SeidelSmith.finrank_ker_fderiv_adjointQuotient`
-/

open Polynomial SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ} {μ : Fin (2 * n) → ℂ}

/-- Fibres are closed. -/
theorem isClosed_fibre (hn : 1 ≤ n) (hμ : ∑ k, μ k = 0) : IsClosed (fibre n μ) := by
  rw [fibre_eq_preimage hn hμ]
  exact isClosed_singleton.preimage (contDiff_adjointQuotient n).continuous

/-- Fibres are not empty. -/
theorem nonempty_fibre (hn : 1 ≤ n) (hμ : ∑ k, μ k = 0) : (fibre n μ).Nonempty := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (2 * n))))
    (n := n) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨y, hy, -⟩ := exists_mem_fibre hn hμ hs
  exact ⟨y, hy⟩

/-- The kernel of the differential at a regular point. -/
theorem finrank_ker_fderiv_adjointQuotient {y : Slice n}
    (hy : Function.Surjective (fderiv ℂ (adjointQuotient n) y)) :
    Module.finrank ℂ (LinearMap.ker (fderiv ℂ (adjointQuotient n) y).toLinearMap) = 2 * n := by
  have h := (fderiv ℂ (adjointQuotient n) y).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hy, finrank_top, finrank_slice, Module.finrank_fin_fun] at h
  omega

/-- **The fibres over distinct points are submanifolds.** -/
theorem isSubmanifold_fibre (hn : 1 ≤ n) (hμ : ∑ k, μ k = 0) (hi : Function.Injective μ) :
    HigherBord.IsSubmanifold (4 * n) (fibre n μ) := by
  intro y hy
  have h1 : Module.finrank ℝ (Fin (2 * n - 1) → ℂ) =
      Module.finrank ℝ (Fin (2 * (2 * n - 1)) → ℝ) := by
    rw [finrank_real_of_complex, Module.finrank_fin_fun, Module.finrank_fin_fun]
  let e := ContinuousLinearEquiv.ofFinrankEq h1
  let c : Fin (2 * n - 1) → ℂ := fun k => (∏ k, (X - C (μ k))).coeff k
  have h2 : ContDiff ℝ ∞ (adjointQuotient n) :=
    ((contDiff_adjointQuotient n).of_le le_top).restrict_scalars ℝ
  refine ⟨2 * (2 * n - 1), fun y => e (adjointQuotient n y - c), ?_,
    e.contDiff.comp (h2.sub contDiff_const), ?_, Set.univ, isOpen_univ, trivial, ?_⟩
  · rw [finrank_real_of_complex, finrank_slice]
    omega
  · have h3 : HasFDerivAt (fun y => e (adjointQuotient n y - c))
        ((e : (Fin (2 * n - 1) → ℂ) →L[ℝ] (Fin (2 * (2 * n - 1)) → ℝ)).comp
          ((fderiv ℂ (adjointQuotient n) y).restrictScalars ℝ)) y :=
      e.hasFDerivAt.comp y ((((contDiff_adjointQuotient n).differentiable
        (by simp) y).hasFDerivAt.restrictScalars ℝ).sub_const c)
    rw [h3.fderiv]
    exact e.surjective.comp ((forall_surjective_fderiv_iff hn hμ).2 hi y hy)
  · rw [Set.inter_univ, Set.inter_univ, fibre_eq_preimage hn hμ]
    ext z
    simp [sub_eq_zero, c]

end FurtherProofs.SeidelSmith
