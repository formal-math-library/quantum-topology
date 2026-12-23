import Canon.Surface.MappingClassGroup
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Alexander trick for homeomorphisms with bounded support

A homeomorphism `φ` of a real normed space that fixes every point outside a ball about the origin is
isotopic to the identity, by an isotopy that fixes the same points: its stage at the time `t > 0` is
`x ↦ t • φ (t⁻¹ • x)`.

## Main statements

* `Published2.OpenHandle.mem_isotopicToOne_of_fixes_compl_closedBall`: the isotopy.
-/

open Metric Set Filter Topology

namespace Published2.OpenHandle

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For a continuous bounded map `d` the map `(t, x) ↦ x + t • d (t⁻¹ • x)` is continuous, also at
the time `0`. -/
theorem continuous_add_smul_inv_smul {d : X → X} (hd : Continuous d) {C : ℝ}
    (hC : ∀ x, ‖d x‖ ≤ C) : Continuous fun p : ℝ × X => p.2 + p.1 • d (p.1⁻¹ • p.2) := by
  refine continuous_snd.add (continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_)
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : Tendsto (fun p : ℝ × X => |p.1| * C) (𝓝 (0, x)) (𝓝 0) := by
      have h : Continuous fun p : ℝ × X => |p.1| * C := by fun_prop
      simpa using h.tendsto (0, x)
    have h1 : Tendsto (fun p : ℝ × X => p.1 • d (p.1⁻¹ • p.2)) (𝓝 (0, x)) (𝓝 0) := by
      refine squeeze_zero_norm (fun p => ?_) h0
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    simpa [ContinuousAt] using h1
  · have h1 : ContinuousAt (fun p : ℝ × X => p.1⁻¹ • p.2) (t, x) :=
      (continuousAt_fst.inv₀ ht).smul continuousAt_snd
    exact continuousAt_fst.smul (hd.continuousAt.comp h1)

omit [NormedSpace ℝ X] in
/-- A homeomorphism that fixes every point outside the ball of radius `R` maps this ball into
itself. -/
theorem norm_apply_le_of_fixes {φ : X ≃ₜ X} {R : ℝ} (hφ : φ ∈ Homeomorph.fixing (closedBall 0 R)ᶜ)
    {x : X} (hx : ‖x‖ ≤ R) : ‖φ x‖ ≤ R := by
  by_contra h
  have h1 : φ (φ x) = φ x := hφ _ (by simpa using h)
  exact h (by rwa [φ.injective h1])

/-- **The Alexander trick.** A homeomorphism of a real normed space that fixes every point outside a
ball about the origin is isotopic to the identity through homeomorphisms of the same kind. -/
theorem mem_isotopicToOne_of_fixes_compl_closedBall {R : ℝ} (hR : 0 ≤ R)
    (φ : Homeomorph.fixing (closedBall (0 : X) R)ᶜ) :
    φ ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (closedBall (0 : X) R)ᶜ) := by
  have hfix : ∀ x : X, R < ‖x‖ → φ.1 x = x := fun x hx => φ.2 x (by simpa using hx)
  have hC : ∀ x : X, ‖φ.1 x - x‖ ≤ 2 * R := fun x => by
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact (norm_sub_le _ _).trans (by linarith [norm_apply_le_of_fixes φ.2 hx])
    · rw [hfix x hx, sub_self, norm_zero]
      linarith
  have hc := continuous_add_smul_inv_smul (φ.1.continuous.sub continuous_id) hC
  rw [Homeomorph.mem_isotopicToOne]
  refine Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p : unitInterval × X => p.2 + (p.1 : ℝ) • (φ.1 ((p.1 : ℝ)⁻¹ • p.2) - (p.1 : ℝ)⁻¹ • p.2),
      hc.comp (by fun_prop : Continuous fun p : unitInterval × X => ((p.1 : ℝ), p.2))⟩,
      fun x => ?_, fun x => ?_, fun t => ?_⟩)
  · simp
  · simp
  · rcases eq_or_ne (t : ℝ) 0 with ht | ht
    · exact ⟨1, one_mem _, fun x => by simp [ht]⟩
    · refine ⟨((Homeomorph.smulOfNeZero (t : ℝ) ht).symm.trans φ.1).trans
        (Homeomorph.smulOfNeZero (t : ℝ) ht), fun x hx => ?_, fun x => ?_⟩
      · have hx' : R < ‖x‖ := by simpa using hx
        have h1 : R < ‖(t : ℝ)⁻¹ • x‖ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
          have h2 : (1 : ℝ) ≤ (t : ℝ)⁻¹ := (one_le_inv₀ (lt_of_le_of_ne t.2.1 ht.symm)).2 t.2.2
          nlinarith [norm_nonneg x]
        change (t : ℝ) • φ.1 ((t : ℝ)⁻¹ • x) = x
        rw [hfix _ h1, smul_inv_smul₀ ht]
      · change (t : ℝ) • φ.1 ((t : ℝ)⁻¹ • x) =
          x + (t : ℝ) • (φ.1 ((t : ℝ)⁻¹ • x) - (t : ℝ)⁻¹ • x)
        rw [smul_sub, smul_inv_smul₀ ht, add_sub_cancel]

end Published2.OpenHandle
