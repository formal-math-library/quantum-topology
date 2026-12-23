/-
The flow lines of a vector field on the line.
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flow lines on the line

The vector field `x (1 - x)` on the line has the source `0` and the sink `1`.  The flow lines from
the source to the sink are the translates of the sigmoid function, and none runs back.  They serve
the tests of signed counts.

## Main definitions

* `InstantonFloer.FlowLine.between`: the flow lines from one zero to another.
* `InstantonFloer.FlowLine.IsVelocitySign`: the sign of the velocity.

## Main results

* `InstantonFloer.FlowLine.between_zero_one`, `InstantonFloer.FlowLine.between_one_zero`
-/

open scoped Topology
open Set Filter

noncomputable section

namespace InstantonFloer.FlowLine

/-- The flow lines of the vector field `x (1 - x)` on the line from `p` to `q`. -/
def between (p q : ℝ) : Set (ℝ → ℝ) :=
  {u | (∀ t, HasDerivAt u (u t * (1 - u t)) t) ∧ Tendsto u atBot (𝓝 p) ∧ Tendsto u atTop (𝓝 q)}

/-- The integer `σ` is the sign of the velocity of `u` at time zero. -/
def IsVelocitySign (u : ℝ → ℝ) (σ : ℤ) : Prop :=
  σ = SignType.sign (deriv u 0)

variable {p q : ℝ} {u v : ℝ → ℝ}

/-- Two flow lines with a common value at one time are equal. -/
theorem eq_of_apply_eq {p' q' : ℝ} (hu : u ∈ between p q) (hv : v ∈ between p' q') {c : ℝ}
    (h : u c = v c) : u = v := by
  have hcont : Continuous fun t => u t + v t - 1 :=
    ((continuous_iff_continuousAt.2 fun t => (hu.1 t).continuousAt).add
      (continuous_iff_continuousAt.2 fun t => (hv.1 t).continuousAt)).sub continuous_const
  have hE (t : ℝ) :
      HasDerivAt (fun t => Real.exp (∫ s in c..t, (u s + v s - 1)) * (u t - v t)) 0 t := by
    have h1 : HasDerivAt (fun t => ∫ s in c..t, (u s + v s - 1)) (u t + v t - 1) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    refine (h1.exp.mul ((hu.1 t).sub (hv.1 t))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  funext t
  have h2 := is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt)
    (fun t => (hE t).deriv) t c
  simp only [h, sub_self, mul_zero, mul_eq_zero, Real.exp_ne_zero, false_or] at h2
  linarith

/-- The translates of a flow line are flow lines. -/
theorem translate_mem (hu : u ∈ between p q) (c : ℝ) : (fun t => u (t + c)) ∈ between p q :=
  ⟨fun t => (hu.1 (t + c)).comp_add_const t c,
    hu.2.1.comp (tendsto_atBot_add_const_right _ c tendsto_id),
    hu.2.2.comp (tendsto_atTop_add_const_right _ c tendsto_id)⟩

/-- The sigmoid function runs from the source to the sink. -/
theorem sigmoid_mem : Real.sigmoid ∈ between 0 1 :=
  ⟨Real.hasDerivAt_sigmoid, Real.tendsto_sigmoid_atBot, Real.tendsto_sigmoid_atTop⟩

/-- A flow line with values on both sides of `1/2` is a translate of the sigmoid function. -/
private theorem exists_eq_translate (hu : u ∈ between p q) {a b : ℝ} (ha : u a < 2⁻¹)
    (hb : 2⁻¹ < u b) : ∃ c, (fun t => Real.sigmoid (t + c)) = u := by
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge
    (continuous_iff_continuousAt.2 fun t => (hu.1 t).continuousAt) ⟨a, ha.le⟩ ⟨b, hb.le⟩
  exact ⟨-c, eq_of_apply_eq (translate_mem sigmoid_mem (-c)) hu (c := c) (by simp [hc])⟩

/-- **The flow lines from the source to the sink** are the translates of the sigmoid function. -/
theorem between_zero_one : between 0 1 = range fun c t => Real.sigmoid (t + c) := by
  refine Subset.antisymm (fun u hu => ?_) (range_subset_iff.2 (translate_mem sigmoid_mem))
  obtain ⟨a, ha⟩ := (hu.2.1.eventually_lt_const (by norm_num : (0 : ℝ) < 2⁻¹)).exists
  obtain ⟨b, hb⟩ := (hu.2.2.eventually_const_lt (by norm_num : (2⁻¹ : ℝ) < 1)).exists
  exact exists_eq_translate hu ha hb

/-- They are the translates of each of them. -/
theorem range_translate (hu : u ∈ between 0 1) : (range fun c t => u (t + c)) = between 0 1 := by
  refine Subset.antisymm (range_subset_iff.2 (translate_mem hu)) ?_
  obtain ⟨c, rfl⟩ := between_zero_one.le hu
  rw [between_zero_one]
  rintro _ ⟨b, rfl⟩
  exact ⟨b - c, funext fun t => by simp [add_assoc]⟩

/-- **No flow line runs from the sink to the source.** -/
theorem between_one_zero : between 1 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨a, ha⟩ := (hu.2.2.eventually_lt_const (by norm_num : (0 : ℝ) < 2⁻¹)).exists
  obtain ⟨b, hb⟩ := (hu.2.1.eventually_const_lt (by norm_num : (2⁻¹ : ℝ) < 1)).exists
  obtain ⟨c, rfl⟩ := exists_eq_translate hu ha hb
  exact zero_ne_one (tendsto_nhds_unique (translate_mem sigmoid_mem c).2.1 hu.2.1)

/-- From the source to the sink the velocity is positive. -/
theorem isVelocitySign_iff (hu : u ∈ between 0 1) {σ : ℤ} : IsVelocitySign u σ ↔ σ = 1 := by
  obtain ⟨c, rfl⟩ := between_zero_one.le hu
  rw [IsVelocitySign, (hu.1 0).deriv,
    sign_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))]
  rfl

/-- The reflected flow line has the opposite sign. -/
theorem isVelocitySign_neg {σ : ℤ} : IsVelocitySign (-u) σ ↔ IsVelocitySign u (-σ) := by
  rw [IsVelocitySign, IsVelocitySign, deriv.neg, Left.sign_neg, SignType.coe_neg,
    ← neg_eq_iff_eq_neg]

/-- The reflected flow lines from the source are others. -/
theorem between_ne_neg : between 0 1 ≠ Neg.neg '' between 0 1 := fun h => by
  obtain ⟨u, hu, e⟩ := h.le sigmoid_mem
  have h1 : IsVelocitySign (-u) 1 := e ▸ (isVelocitySign_iff sigmoid_mem).2 rfl
  simpa using (isVelocitySign_iff hu).1 (isVelocitySign_neg.1 h1)

end InstantonFloer.FlowLine
