/-
The deformation of a map of local degree one, including its centre.
-/
import Canon.Lemmas.Topology.LocalDegreeNormed

/-!
# The deformation of a map of local degree one

A map that has local degree one at a point is joined, on a punctured ball, to a translation by maps
that miss the image of the point.  Rescaled, this deformation extends continuously to the centre of
the ball.

* `Published2.LocalDegree.exists_deformation`: this statement.
-/

open Metric Filter Set
open scoped Topology

namespace Published2.LocalDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map `g` of local degree one at `x` is deformed, on a neighbourhood of `x`, to the
translation which carries `x` to `g x`, through maps which send only `x` to `g x`. -/
theorem exists_deformation {g : E → E} {x : E} (hg : IsOrientationPreservingAt g x) :
    ∃ (U : Set E) (G : E × ℝ → E), U ∈ 𝓝 x ∧ ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ v ∈ U, G (v, 0) = g v ∧ G (v, 1) - g x = v - x ∧
        ∀ t ∈ Icc (0 : ℝ) 1, G (v, t) = g x ↔ v = x := by
  have hcont := hg.eventually_continuousAt
  obtain ⟨-, ε₀, hε₀, φ₀, ψ₀, hφ₀, hψ₀, hhom₀⟩ := hg
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hcont
  obtain ⟨φ, ψ, hφ, hψ, hhom⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ₀ hψ₀ hhom₀ (min_le_left ε₀ δ)
  have hε : 0 < min ε₀ δ := lt_min hε₀ hδ
  have hgc : ∀ v ∈ ball x (min ε₀ δ), ContinuousAt g v := fun v hv =>
    hball ((mem_ball.1 hv).trans_le (min_le_right _ _))
  set ε := min ε₀ δ
  obtain ⟨H, hHc, hH0, hH1, hHne, hHz⟩ :=
    NonvanishingHomotopy.exists_continuousOn_of_homotopic hhom
  have hS : IsOpen (ball x ε \ {x}) := isOpen_ball.sdiff isClosed_singleton
  have hunit : ∀ w : E, ‖‖w‖⁻¹ • w‖ ≤ 1 := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hsmul : ∀ w : E, w ≠ 0 → ‖w‖ • (‖w‖⁻¹ • w) = w := by
    intro w hw
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  set G : E × ℝ → E := fun z => g x +
    ((1 - z.2) * ‖g z.1 - g x‖ + z.2 * ‖z.1 - x‖) • (‖H (z.2, z.1)‖⁻¹ • H (z.2, z.1))
    with hG_def
  have hGx : ∀ t : ℝ, G (x, t) = g x := by
    intro t
    have h0 : H (t, x) = 0 := hHz t x (fun hx => hx.2 rfl)
    simp [hG_def, h0]
  refine ⟨ball x ε, G, ball_mem_nhds x hε, ?_, ?_⟩
  · rintro ⟨v, t⟩ ⟨hv, ht⟩
    by_cases hvx : v = x
    · subst hvx
      -- at the centre the deformation is squeezed to the image point
      have hbound : ∀ z ∈ ball v ε ×ˢ Icc (0 : ℝ) 1, ‖G z - g v‖ ≤ ‖g z.1 - g v‖ + ‖z.1 - v‖ := by
        rintro ⟨w, r⟩ ⟨-, hr⟩
        have hc0 : 0 ≤ (1 - r) * ‖g w - g v‖ + r * ‖w - v‖ :=
          add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) (norm_nonneg _))
            (mul_nonneg hr.1 (norm_nonneg _))
        have hc1 : (1 - r) * ‖g w - g v‖ + r * ‖w - v‖ ≤ ‖g w - g v‖ + ‖w - v‖ :=
          add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hr.1))
            (mul_le_of_le_one_left (norm_nonneg _) hr.2)
        show ‖g v + ((1 - r) * ‖g w - g v‖ + r * ‖w - v‖) • (‖H (r, w)‖⁻¹ • H (r, w)) - g v‖
          ≤ ‖g w - g v‖ + ‖w - v‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        exact (mul_le_of_le_one_right hc0 (hunit _)).trans hc1
      have hlim : Tendsto (fun z : E × ℝ => ‖g z.1 - g v‖ + ‖z.1 - v‖)
          (𝓝[ball v ε ×ˢ Icc (0 : ℝ) 1] (v, t)) (𝓝 0) := by
        have hc : ContinuousAt (fun z : E × ℝ => ‖g z.1 - g v‖ + ‖z.1 - v‖) (v, t) := by
          have h1 : ContinuousAt (fun z : E × ℝ => g z.1) (v, t) :=
            ContinuousAt.comp (f := Prod.fst) (x := (v, t)) (hgc v hv) continuousAt_fst
          exact (h1.sub continuousAt_const).norm.add (continuousAt_fst.sub continuousAt_const).norm
        have h1 := hc.tendsto
        simp only [sub_self, norm_zero, add_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      show Tendsto G (𝓝[ball v ε ×ˢ Icc (0 : ℝ) 1] (v, t)) (𝓝 (G (v, t)))
      rw [hGx t, tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg _)
        (eventually_nhdsWithin_of_forall hbound) hlim
    · have hmem : (univ : Set ℝ) ×ˢ (ball x ε \ {x}) ∈ 𝓝 (t, v) :=
        (isOpen_univ.prod hS).mem_nhds ⟨mem_univ _, hv, hvx⟩
      have hH : ContinuousAt (fun z : E × ℝ => H (z.2, z.1)) (v, t) :=
        ContinuousAt.comp (f := fun z : E × ℝ => (z.2, z.1)) (x := (v, t))
          (hHc.continuousAt hmem)
          (by fun_prop : Continuous fun z : E × ℝ => (z.2, z.1)).continuousAt
      have hne : H (t, v) ≠ 0 := hHne t v ⟨hv, hvx⟩
      have hinv : ContinuousAt (fun z : E × ℝ => ‖H (z.2, z.1)‖⁻¹) (v, t) :=
        hH.norm.inv₀ (norm_ne_zero_iff.2 hne)
      have hgv : ContinuousAt (fun z : E × ℝ => g z.1) (v, t) :=
        ContinuousAt.comp (f := Prod.fst) (x := (v, t)) (hgc v hv) continuousAt_fst
      have hsc : ContinuousAt (fun z : E × ℝ =>
          (1 - z.2) * ‖g z.1 - g x‖ + z.2 * ‖z.1 - x‖) (v, t) :=
        ((continuousAt_const.sub continuousAt_snd).mul (hgv.sub continuousAt_const).norm).add
          (continuousAt_snd.mul (continuousAt_fst.sub continuousAt_const).norm)
      exact (continuousAt_const.add (hsc.smul (hinv.smul hH))).continuousWithinAt
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      exact ⟨hGx 0, by rw [hGx 1, sub_self, sub_self], fun t _ => ⟨fun _ => rfl, fun _ => hGx t⟩⟩
    · have hvS : v ∈ ball x ε \ {x} := ⟨hv, hvx⟩
      have h0 : H (0, v) = g v - g x := (hH0 ⟨v, hvS⟩).trans (hφ ⟨v, hvS⟩)
      have hgv : g v - g x ≠ 0 := h0 ▸ hHne 0 v hvS
      have hvx' : v - x ≠ 0 := sub_ne_zero.2 hvx
      refine ⟨?_, ?_, fun t ht => ⟨fun hG => ?_, fun hx => absurd hx hvx⟩⟩
      · show g x + ((1 - 0) * ‖g v - g x‖ + 0 * ‖v - x‖) • (‖H (0, v)‖⁻¹ • H (0, v)) = g v
        rw [h0, sub_zero, one_mul, zero_mul, add_zero, hsmul _ hgv, add_sub_cancel]
      · have h1 : H (1, v) = v - x := (hH1 ⟨v, hvS⟩).trans (hψ ⟨v, hvS⟩)
        show g x + ((1 - 1) * ‖g v - g x‖ + 1 * ‖v - x‖) • (‖H (1, v)‖⁻¹ • H (1, v)) - g x = v - x
        rw [h1, sub_self, zero_mul, one_mul, zero_add, hsmul _ hvx', add_sub_cancel_left]
      · exfalso
        have hne : H (t, v) ≠ 0 := hHne t v hvS
        have hc : 0 < (1 - t) * ‖g v - g x‖ + t * ‖v - x‖ := by
          rcases eq_or_lt_of_le ht.1 with h0 | h0
          · rw [← h0]
            simpa using hgv
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (norm_nonneg _))
              (mul_pos h0 (norm_pos_iff.2 hvx'))
        have h2 : ((1 - t) * ‖g v - g x‖ + t * ‖v - x‖) • (‖H (t, v)‖⁻¹ • H (t, v)) = 0 := by
          have h3 : G (v, t) - g x = 0 := sub_eq_zero.2 hG
          rwa [hG_def, add_sub_cancel_left] at h3
        rcases smul_eq_zero.1 h2 with h4 | h4
        · exact hc.ne' h4
        · rcases smul_eq_zero.1 h4 with h5 | h5
          · exact norm_ne_zero_iff.2 hne (inv_eq_zero.1 h5)
          · exact hne h5

end Published2.LocalDegree
