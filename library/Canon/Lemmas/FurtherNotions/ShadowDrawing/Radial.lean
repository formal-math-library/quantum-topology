/-
Homeomorphisms of a disc times an interval that keep the directions in the disc.
-/
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# Radial homeomorphisms of a tube

A family of increasing functions of the distance from the centre gives a homeomorphism of a disc
times an interval.

## Main results

* `FurtherNotions.ShadowDrawing.exists_radial`.
-/

noncomputable section

open Metric Set Topology

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

/-- A complex function is continuous if it is so off the zeros of a bound of its norm. -/
theorem continuous_of_norm_le {X : Type*} [TopologicalSpace X] {f : X → ℂ} {u : X → ℝ}
    (hu : Continuous u) (hf : ∀ x, ‖f x‖ ≤ u x) (h : ContinuousOn f {x | u x ≠ 0}) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : u x = 0
  · have h0 : f x = 0 := norm_le_zero_iff.1 ((hf x).trans_eq hx)
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm hf (hx ▸ hu.tendsto x)
  · exact h.continuousAt ((isOpen_ne.preimage hu).mem_nhds hx)

/-- **The homeomorphism of a tube** with given distances from the axis. -/
theorem exists_radial {ρ : ℝ × I → ℝ} (hρ : Continuous ρ) (h0 : ∀ t, ρ (0, t) = 0)
    (h1 : ∀ t, ρ (1, t) = 1) (hm : ∀ t, StrictMonoOn (fun r => ρ (r, t)) (Icc 0 1)) :
    ∃ R : C(closedBall (0 : ℂ) 1 × I, closedBall (0 : ℂ) 1),
      (∀ t, Function.Bijective fun z => R (z, t)) ∧ (∀ z t, ‖(R (z, t) : ℂ)‖ = ρ (‖(z : ℂ)‖, t)) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (r : ℝ) (w : Circle) (t : I), 0 ≤ r → (z : ℂ) = r * w →
          (R (z, t) : ℂ) = ρ (r, t) * w := by
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ρ (r, t) ∈ Icc (0 : ℝ) 1 := fun r hr t =>
    ⟨(h0 t).ge.trans ((hm t).monotoneOn (left_mem_Icc.2 zero_le_one) hr hr.1),
      ((hm t).monotoneOn hr (right_mem_Icc.2 zero_le_one) hr.2).trans (h1 t).le⟩
  have hB : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩
  let f : closedBall (0 : ℂ) 1 × I → ℂ := fun x => ρ (‖(x.1 : ℂ)‖, x.2) * Jordan.dir x.1
  have hf : ∀ x, ‖f x‖ = ρ (‖(x.1 : ℂ)‖, x.2) := fun x => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hmem _ (hB x.1) x.2).1]
  have hu : Continuous fun x : closedBall (0 : ℂ) 1 × I => ρ (‖(x.1 : ℂ)‖, x.2) := by fun_prop
  have hfc : Continuous f := by
    refine continuous_of_norm_le hu (fun x => (hf x).le) ?_
    refine (Complex.continuous_ofReal.comp hu).continuousOn.mul
      (continuous_subtype_val.comp_continuousOn (Jordan.continuousOn_dir.comp
        (continuous_subtype_val.comp continuous_fst).continuousOn fun x hx h => hx ?_))
    rw [show (x.1 : ℂ) = 0 from h, norm_zero, h0]
  have hval : ∀ (z : closedBall (0 : ℂ) 1) (r : ℝ) (w : Circle) (t : I), 0 ≤ r →
      (z : ℂ) = r * w → f (z, t) = ρ (r, t) * w := by
    intro z r w t hr h
    simp only [f]
    rw [h, Jordan.norm_ofReal_mul_circle hr]
    rcases hr.eq_or_lt with rfl | hr
    · rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [Jordan.dir_ofReal_mul hr]
  refine ⟨⟨fun x => ⟨f x, mem_closedBall_zero_iff.2 ((hf x).trans_le (hmem _ (hB x.1) x.2).2)⟩,
    hfc.subtype_mk _⟩, fun t => ⟨fun z z' h => ?_, fun y => ?_⟩, fun z t => hf _, hval⟩
  · have h2 : f (z, t) = f (z', t) := congrArg Subtype.val h
    have h3 := congrArg norm h2
    rw [hf, hf] at h3
    have h4 : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ := (hm t).injOn (hB z) (hB z') h3
    by_cases hz : (z : ℂ) = 0
    · rw [hz, norm_zero] at h4
      exact Subtype.ext (hz.trans (norm_eq_zero.1 h4.symm).symm)
    · have hz' : (z' : ℂ) ≠ 0 := norm_ne_zero_iff.1 (h4 ▸ norm_ne_zero_iff.2 hz)
      have h5 : ρ (‖(z : ℂ)‖, t) ≠ 0 := by
        rw [← h0 t]
        exact ((hm t).injOn.ne_iff (hB z) (left_mem_Icc.2 zero_le_one)).2 (norm_ne_zero_iff.2 hz)
      simp only [f] at h2
      rw [← h4] at h2
      refine Subtype.ext ?_
      rw [← Jordan.norm_mul_dir hz, ← Jordan.norm_mul_dir hz', ← h4,
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h5) h2]
  · obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc zero_le_one
      (f := fun r => ρ (r, t)) (by fun_prop) (show ‖(y : ℂ)‖ ∈ Icc (ρ (0, t)) (ρ (1, t)) by
        rw [h0, h1]
        exact hB y)
    refine ⟨⟨r * Jordan.dir y, ?_⟩, Subtype.ext ((hval _ r (Jordan.dir y) t hr.1 rfl).trans ?_)⟩
    · rw [mem_closedBall_zero_iff, Jordan.norm_ofReal_mul_circle hr.1]
      exact hr.2
    · rw [show ρ (r, t) = ‖(y : ℂ)‖ from hr']
      by_cases hy : (y : ℂ) = 0
      · rw [hy, norm_zero, Complex.ofReal_zero, zero_mul]
      · exact Jordan.norm_mul_dir hy

end FurtherNotions.ShadowDrawing
