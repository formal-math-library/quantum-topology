/-
Functions of the time and a point with exponential bounds towards both ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightFactor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.WeightedField

/-!
# Exponential bounds towards both ends

A function of the time and a point is weighted by the smooth exponential weight of two rates exactly
when on each compact set its derivatives are bounded by the first exponential at negative times and
by the second at positive ones.

## Main result

* `FurtherProofs.InstantonKnot.isWeightedOn_weightExponent_iff`: the two bounds.
-/

open Set
open FarTopology.InstantonClosed.Cylinder
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The weight at negative times. -/
theorem exp_neg_weightExponent_of_nonpos {r s t : ℝ} (ht : t ≤ 0) :
    Real.exp (-weightExponent r s t) ≤ Real.exp |r| * Real.exp (r * |t|) ∧
      Real.exp (r * |t|) ≤ Real.exp |r| * Real.exp (-weightExponent r s t) := by
  have h := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := r) (b := s) ht)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp, abs_of_nonpos ht]
  constructor <;> linarith [h.1, h.2]

/-- The weight at positive times. -/
theorem exp_neg_weightExponent_of_nonneg {r s t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-weightExponent r s t) ≤ Real.exp |s| * Real.exp (-s * |t|) ∧
      Real.exp (-s * |t|) ≤ Real.exp |s| * Real.exp (-weightExponent r s t) := by
  have h := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := r) (b := s) ht)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp, abs_of_nonneg ht]
  constructor <;> linarith [h.1, h.2]

/-- **Exponential bounds towards both ends.** -/
theorem isWeightedOn_weightExponent_iff {r s : ℝ} {U : Set E} {f : ℝ × E → F} :
    IsWeightedOn (fun t => Real.exp (-weightExponent r s t)) U f ↔
      ContDiffOn ℝ ∞ f (univ ×ˢ U) ∧ ∀ K, IsCompact K → K ⊆ U → ∀ k : ℕ,
        (∃ c, ∀ t ≤ 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * Real.exp (r * |t|)) ∧
          ∃ c, ∀ t ≥ 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * Real.exp (-s * |t|) := by
  refine and_congr_right fun _ => forall₃_congr fun K _ _ => ⟨fun h k => ?_, fun h N => ⟨fun k _ =>
    ?_⟩⟩
  · obtain ⟨C, hC, h'⟩ := (h k).exists_le fun _ _ => (Real.exp_pos _).le
    refine ⟨⟨C * Real.exp |r|, fun t ht x hx => ?_⟩, ⟨C * Real.exp |s|, fun t ht x hx => ?_⟩⟩
    · rw [mul_assoc]
      exact (h' k le_rfl (t, x) ⟨mem_univ _, hx⟩).trans
        (mul_le_mul_of_nonneg_left (exp_neg_weightExponent_of_nonpos ht).1 hC)
    · rw [mul_assoc]
      exact (h' k le_rfl (t, x) ⟨mem_univ _, hx⟩).trans
        (mul_le_mul_of_nonneg_left (exp_neg_weightExponent_of_nonneg ht).1 hC)
  · obtain ⟨⟨c, hc⟩, d, hd⟩ := h k
    refine ⟨max (|c| * Real.exp |r|) (|d| * Real.exp |s|), fun z hz => ?_⟩
    rcases le_total z.1 0 with ht | ht
    · refine (hc z.1 ht z.2 hz.2).trans ?_
      refine (mul_le_mul (le_abs_self c) (exp_neg_weightExponent_of_nonpos (s := s) ht).2
        (Real.exp_pos _).le (abs_nonneg c)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · refine (hd z.1 ht z.2 hz.2).trans ?_
      refine (mul_le_mul (le_abs_self d) (exp_neg_weightExponent_of_nonneg (r := r) ht).2
        (Real.exp_pos _).le (abs_nonneg d)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end FurtherProofs.InstantonKnot
