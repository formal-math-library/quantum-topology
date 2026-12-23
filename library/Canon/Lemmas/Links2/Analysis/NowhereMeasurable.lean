/-
A function to a Hilbert space that is measurable on no set of positive measure.
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A nowhere measurable function

The function that sends a point to the vector of the standard basis of the Hilbert space `ℓ²` that
belongs to it takes values at distance at least one from each other.  So it is measurable on no set
of positive measure.
-/

namespace Published2.NowhereMeasurable

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {E : Type*} [DecidableEq E]

/-- The function that sends a point to its vector of the standard basis. -/
noncomputable def basisVector (x : E) : lp (fun _ : E => ℝ) 2 :=
  lp.single 2 x 1

/-- The vectors of the standard basis are not zero. -/
theorem basisVector_ne_zero (x : E) : basisVector x ≠ 0 := fun h => by
  have h1 := congrArg (fun f : lp (fun _ : E => ℝ) 2 => (f : E → ℝ) x) h
  simp [basisVector] at h1

/-- Different vectors of the standard basis have distance at least one. -/
theorem one_le_dist_basisVector {x y : E} (h : x ≠ y) :
    1 ≤ dist (basisVector x) (basisVector y) := by
  have h1 := lp.norm_apply_le_norm two_ne_zero (basisVector x - basisVector y) x
  rw [dist_eq_norm]
  refine le_trans ?_ h1
  simp [basisVector, h]

variable [MeasurableSpace E] {μ : Measure E} [NullSingletonClass μ]

/-- A product of the function with a real function is measurable only if that vanishes almost
everywhere. -/
theorem ae_eq_zero_of_aestronglyMeasurable_smul {φ : E → ℝ}
    (h : AEStronglyMeasurable (fun x => φ x • basisVector x) μ) : φ =ᵐ[μ] 0 := by
  obtain ⟨g, hg, he⟩ := h
  have hsep : IsSeparable (Submodule.span ℝ (range g) : Set (lp (fun _ : E => ℝ) 2)) :=
    hg.isSeparable_range.span
  have := hsep.separableSpace
  have hc : {x | φ x ≠ 0 ∧ φ x • basisVector x = g x}.Countable := by
    refine PairwiseDisjoint.countable_of_isOpen (s := fun x =>
      {t : (Submodule.span ℝ (range g) : Set (lp (fun _ : E => ℝ) 2)) |
        dist (t : lp (fun _ : E => ℝ) 2) (basisVector x) < 1 / 2}) ?_ ?_ ?_
    · refine fun x _ y _ hxy => disjoint_left.2 fun t ht ht' => ?_
      have h1 := dist_triangle_left (basisVector x) (basisVector y) (t : lp (fun _ : E => ℝ) 2)
      have h2 := one_le_dist_basisVector hxy
      rw [mem_ofPred_eq] at ht ht'
      linarith
    · exact fun x _ => isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    · rintro x ⟨h0, hx⟩
      refine ⟨⟨basisVector x, ?_⟩, by simp⟩
      have h1 := (Submodule.span ℝ (range g)).smul_mem (φ x)⁻¹ (Submodule.subset_span ⟨x, rfl⟩)
      rwa [← hx, inv_smul_smul₀ h0] at h1
  filter_upwards [he, hc.ae_notMem μ] with x hx hxS
  by_contra h0
  exact hxS ⟨h0, hx⟩

/-- So its integrals against all real functions are the default value zero. -/
theorem integral_smul_basisVector (φ : E → ℝ) : ∫ x, φ x • basisVector x ∂μ = 0 := by
  by_cases h : AEStronglyMeasurable (fun x => φ x • basisVector x) μ
  · have h1 := ae_eq_zero_of_aestronglyMeasurable_smul h
    rw [integral_congr_ae (h1.mono fun x hx => by
      show φ x • basisVector x = 0
      rw [hx, Pi.zero_apply, zero_smul]), integral_zero]
  · exact integral_non_aestronglyMeasurable h

end Published2.NowhereMeasurable
