import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.FromForm
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.PositiveForm
import Canon.FurtherNotions.AffineHilbertRep.Witnesses.Annular
import Canon.FurtherNotions.AffineHilbertRep.Witnesses.EmptyForm

/-!
# The Hilbert representations of the cell modules

The invariant form on the cell modules `W_{t,z}` is positive semidefinite exactly when the Hilbert
representations with the invariants of these modules exist.

## Main results

* `FurtherNotions.exists_isIrreducible_rotation_iff`: lowest weight `k ≥ 1`.
* `FurtherNotions.exists_isIrreducible_loop_iff`, `FurtherNotions.exists_isIrreducible_shading_iff`: lowest
  weight zero.
-/

namespace FurtherNotions

open AnnularTL AffineHilbertRep

variable {δ : ℝ} {z : ℂˣ}

/-- The Hilbert representation of lowest weight `k ≥ 1` in which the rotation by two points acts
there as `z ^ 2` exists exactly when the cell modules `W_{2k,z}` carry a positive semidefinite
invariant form. -/
theorem exists_isIrreducible_rotation_iff (k : ℕ+) :
    (∃ V : AffineHilbertRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant (.rotation k ((z : ℂ) ^ 2))) ↔
      CarriesPositiveCellForm (2 * k) z δ :=
  ⟨fun ⟨_, _, h⟩ => h.carriesPositiveCellForm, fun h => h.exists_irreducible⟩

/-- The Hilbert representation of lowest weight zero in which two curves around the hole are worth
`μ ^ 2 > 0` exists exactly when the cell modules `W_{0,z}`, `z + z⁻¹ = μ`, carry a positive
semidefinite invariant form. -/
theorem exists_isIrreducible_loop_iff {μ : ℝ} (hμ : 0 < μ) (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = μ) :
    (∃ V : AffineHilbertRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant (.loop (μ ^ 2))) ↔
      CarriesPositiveCellForm 0 z δ := by
  refine ⟨fun ⟨_, _, h⟩ => carriesPositiveCellForm_zero_of_loop hμ hz h, fun h => ?_⟩
  obtain ⟨V, hV, hi⟩ := Invariant.exists_irreducible_of_carriesPositiveForm (.loop (μ ^ 2))
    (pow_pos hμ 2) (carriesPositiveForm_of_cellForm (.loop (μ ^ 2))
      (relations_loop_le_ker (by rw [hz, Complex.ofReal_pow])) h)
  exact ⟨ofShadedRep V, (isIrreducible_ofShadedRep V).2 hV, (hasInvariant_ofShadedRep V _).2 hi⟩

/-- The two Hilbert representations of lowest weight zero in which two curves around the hole are
worth zero exist exactly when the cell modules `W_{0,z}`, `z + z⁻¹ = 0`, carry a positive
semidefinite invariant form. -/
theorem exists_isIrreducible_shading_iff (hz : (z : ℂ) + (z⁻¹ : ℂˣ) = 0) :
    (∀ s, ∃ V : AffineHilbertRep.{0} δ, V.IsIrreducible ∧ V.HasInvariant (.shading s)) ↔
      CarriesPositiveCellForm 0 z δ := by
  refine ⟨fun h => ?_, fun h s => ?_⟩
  · choose V _ hV using h
    exact carriesPositiveCellForm_zero_of_shading hz hV
  · obtain ⟨V, hV, hi⟩ := Invariant.exists_irreducible_of_carriesPositiveForm (.shading s) trivial
      (carriesPositiveForm_of_cellForm (.shading s) (relations_shading_le_ker s hz) h)
    exact ⟨ofShadedRep V, (isIrreducible_ofShadedRep V).2 hV, (hasInvariant_ofShadedRep V _).2 hi⟩

end FurtherNotions
