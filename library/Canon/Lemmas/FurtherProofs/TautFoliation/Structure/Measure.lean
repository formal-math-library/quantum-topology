/-
Finite measures that finitely many local homeomorphisms change by at most a constant factor.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Measures that are nearly invariant

The holonomy of a foliation need not have an invariant measure.  But every finite measure on a
transversal is at most a finite measure that finitely many holonomy maps change by at most a
constant factor, and the second measure gives points the mass zero if the first one does.

## Main results

* `FurtherProofs.TautFoliation.exists_forall_image_le`: this measure exists.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace FurtherProofs.TautFoliation

variable {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]

/-- The sum of the measures that the maps in `G` pull back from `ν`. -/
private def pullSum (G : Finset (OpenPartialHomeomorph T T)) (ν : Measure T) : Measure T :=
  ∑ g ∈ G, (ν.comap (g.source.domRestrict g)).map Subtype.val

private theorem pullSum_apply (G : Finset (OpenPartialHomeomorph T T)) (ν : Measure T)
    (A : Set T) : pullSum G ν A = ∑ g ∈ G, ν (g '' (A ∩ g.source)) := by
  rw [pullSum, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [(MeasurableEmbedding.subtype_coe g.open_source.measurableSet).map_apply,
    g.isOpenEmbedding_restrict.measurableEmbedding.comap_apply, domRestrict_eq, image_comp,
    Subtype.image_preimage_coe, inter_comm]

/-- A finite measure without point masses is at most a measure of this kind that finitely many
local homeomorphisms change by at most a constant factor. -/
theorem exists_forall_image_le (G : Finset (OpenPartialHomeomorph T T)) (μ₀ : Measure T)
    [IsFiniteMeasure μ₀] [NullSingletonClass μ₀] :
    ∃ μ : Measure T, IsFiniteMeasure μ ∧ NullSingletonClass μ ∧ μ₀ ≤ μ ∧
      ∃ C : ℝ≥0, ∀ g ∈ G, ∀ A ⊆ g.source, μ (g '' A) ≤ C * μ A := by
  set C : ℝ≥0 := 2 * (G.card + 1) with hC
  have hC0 : C ≠ 0 := by positivity
  have hG : (C : ℝ≥0∞)⁻¹ * G.card ≤ 2⁻¹ := by
    rw [ENNReal.inv_mul_le_iff (by simpa) (by simp), hC]
    push_cast
    rw [mul_right_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    exact le_self_add
  set P : ℕ → Measure T := fun n => (pullSum G)^[n] μ₀ with hP
  have hsucc : ∀ n A, P (n + 1) A = ∑ g ∈ G, P n (g '' (A ∩ g.source)) := fun n A => by
    simp only [hP, Function.iterate_succ_apply', pullSum_apply]
  have hle : ∀ n A, P n A ≤ G.card ^ n * μ₀ univ := fun n => by
    induction n with
    | zero => exact fun A => by simpa [hP] using measure_mono (subset_univ A)
    | succ n ih =>
      intro A
      calc P (n + 1) A ≤ ∑ _g ∈ G, (G.card : ℝ≥0∞) ^ n * μ₀ univ :=
            (hsucc n A).trans_le (Finset.sum_le_sum fun g _ => ih _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, pow_succ']; ring
  have hnull : ∀ n x, P n {x} = 0 := fun n => by
    induction n with
    | zero => exact fun x => by simp [hP]
    | succ n ih =>
      intro x
      rw [hsucc]
      refine Finset.sum_eq_zero fun g _ => measure_mono_null ?_ (ih (g x))
      rintro _ ⟨y, ⟨rfl, -⟩, rfl⟩
      rfl
  set μ : Measure T := Measure.sum fun n => ((C : ℝ≥0∞)⁻¹ ^ n) • P n with hμ
  have happ : ∀ A, μ A = ∑' n, (C : ℝ≥0∞)⁻¹ ^ n * P n A := fun A => by
    simp [hμ, Measure.sum_apply_of_countable]
  refine ⟨μ, ⟨?_⟩, ⟨fun x => ?_⟩, ?_, C, fun g hg A hA => ?_⟩
  · calc μ univ ≤ ∑' n : ℕ, 2⁻¹ ^ n * μ₀ univ := by
          rw [happ]
          refine ENNReal.tsum_le_tsum fun n => ?_
          grw [hle n univ, ← mul_assoc, ← mul_pow, hG]
      _ = 2 * μ₀ univ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
      _ < ⊤ := ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  · simp [happ, hnull]
  · refine Measure.le_iff'.2 fun A => ?_
    rw [happ]
    exact (by simp [hP] : μ₀ A = (C : ℝ≥0∞)⁻¹ ^ 0 * P 0 A).trans_le (ENNReal.le_tsum 0)
  · calc μ (g '' A) ≤ ∑' n, C * ((C : ℝ≥0∞)⁻¹ ^ (n + 1) * P (n + 1) A) := by
          rw [happ]
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [pow_succ', ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by simpa) (by simp),
            one_mul, hsucc]
          gcongr
          conv_lhs => rw [← inter_eq_left.2 hA]
          exact Finset.single_le_sum (f := fun h : OpenPartialHomeomorph T T =>
            P n (h '' (A ∩ h.source))) (by simp) hg
      _ = C * ∑' n, (C : ℝ≥0∞)⁻¹ ^ (n + 1) * P (n + 1) A := ENNReal.tsum_mul_left
      _ ≤ C * μ A := by
          rw [happ]
          exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
            fun n => (C : ℝ≥0∞)⁻¹ ^ n * P n A) _

end FurtherProofs.TautFoliation
