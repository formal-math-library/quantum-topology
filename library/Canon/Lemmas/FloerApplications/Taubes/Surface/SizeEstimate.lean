/-
The size of solutions of a massive Cauchy-Riemann equation on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends
import Canon.Lemmas.FloerApplications.Taubes.Surface.MassiveLocal

/-!
# The size of solutions on a punctured surface

A bounded function `f` on a punctured surface is at most a constant times the supremum of
`df(X) + i df(iX) + B f + r f̄` over the mass `r`, if `r` is large and the potential `B` is bounded.

## Main results

* `FarFloer.Taubes.exists_isCoordinate_ball`: coordinates on discs of one size.
* `FarFloer.Taubes.exists_norm_le_of_surfaceOperator`: the size of bounded solutions.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ}

/-- Near every point there are coordinates on discs of one size in which the coefficient changes
little. -/
theorem exists_isCoordinate_ball [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (z₀ : v.Domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ b Ω, IsCoordinate v X Ψ b Ω ∧ ∃ U ∈ 𝓝 z₀, ∃ ρ > 0, ∃ β > 0, ∀ z ∈ U, z ∈ v.interior →
      ∃ ζ, Ψ ζ = z ∧ Metric.ball ζ ρ ⊆ Ω ∧ β ≤ ‖b ζ‖ ∧
        ∀ w ∈ Metric.ball ζ ρ, ‖b w - b ζ‖ ≤ ε * ‖b ζ‖ := by
  by_cases hz₀ : z₀ ∈ v.interior
  · have h := isCoordinate_chart hX z₀
    refine ⟨_, _, _, h, ?_⟩
    set b := fun w => (conj (fieldInChart v X z₀ w))⁻¹ with hb
    set Ω := (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior with hΩ
    have h0 : chartAt ℂ z₀ z₀ ∈ Ω := ⟨mem_chart_target ℂ z₀, by simpa using hz₀⟩
    have hb0 : 0 < ‖b (chartAt ℂ z₀ z₀)‖ := norm_pos_iff.2 (h.ne_zero h0)
    have h1 : ∀ᶠ w in 𝓝 (chartAt ℂ z₀ z₀), w ∈ Ω ∧
        ‖b w - b (chartAt ℂ z₀ z₀)‖ < min (1 / 2) (ε / 4) * ‖b (chartAt ℂ z₀ z₀)‖ := by
      refine (h.isOpen.eventually_mem h0).and ?_
      have h2 := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds h0)).continuousAt.sub_const
        (b (chartAt ℂ z₀ z₀))).norm
      exact h2.eventually_lt_const (by simp only [sub_self, norm_zero]; positivity)
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨(chartAt ℂ z₀).source ∩ chartAt ℂ z₀ ⁻¹' Metric.ball (chartAt ℂ z₀ z₀) (ρ / 2),
      ((chartAt ℂ z₀).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ z₀, Metric.mem_ball_self (half_pos hρ)⟩, ρ / 2, half_pos hρ,
      ‖b (chartAt ℂ z₀ z₀)‖ / 2, half_pos hb0, fun z hz _ => ?_⟩
    have h3 : Metric.ball (chartAt ℂ z₀ z) (ρ / 2) ⊆ Metric.ball (chartAt ℂ z₀ z₀) ρ :=
      Metric.ball_subset_ball' (by linarith [Metric.mem_ball.1 hz.2])
    have h4 := (h2 _ (h3 (Metric.mem_ball_self (half_pos hρ)))).2
    have h5 : ‖b (chartAt ℂ z₀ z₀)‖ / 2 ≤ ‖b (chartAt ℂ z₀ z)‖ := by
      have h6 := norm_sub_norm_le (b (chartAt ℂ z₀ z₀)) (b (chartAt ℂ z₀ z))
      rw [norm_sub_rev] at h6
      have h7 := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (ε / 4)) hb0.le
      linarith
    refine ⟨chartAt ℂ z₀ z, (chartAt ℂ z₀).left_inv hz.1, fun w hw => (h2 w (h3 hw)).1, h5,
      fun w hw => ?_⟩
    have h6 := (h2 w (h3 hw)).2
    have h7 := norm_sub_le_norm_sub_add_norm_sub (b w) (b (chartAt ℂ z₀ z₀)) (b (chartAt ℂ z₀ z))
    rw [norm_sub_rev (b (chartAt ℂ z₀ z₀)) (b (chartAt ℂ z₀ z))] at h7
    have h8 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / 4)) hb0.le
    have h9 := mul_le_mul_of_nonneg_left h5 hε.le
    linarith
  · have hp : z₀ ∈ v.punctures := by
      by_contra h
      exact hz₀ h
    obtain ⟨R, h, -⟩ := exists_isCoordinate_end hX hp (P := fun _ => True) (by simp)
    refine ⟨_, _, _, h, {z | z ≠ z₀ → z ∈ (chartAt ℂ z₀).source ∧
      R + 1 < σ z₀ * (endCoordinate v z₀ (σ z₀) z).re}, ?_, min 1 (ε / (2 * Real.pi * |l z₀| + 1)),
      by positivity, 1, one_pos, fun z hz hzi => ?_⟩
    · have h1 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ (chartAt ℂ z₀).source :=
        nhdsWithin_le_nhds ((chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀))
      exact eventually_nhdsWithin_iff.1
        (h1.and ((tendsto_re_endCoordinate z₀ (σ z₀)).eventually_gt_atTop (R + 1)))
    · have hzz : z ≠ z₀ := fun h => hz₀ (h ▸ hzi)
      obtain ⟨h1, h2⟩ := hz hzz
      have hs : |((σ z₀ : ℤ) : ℝ)| = 1 := by
        rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (σ z₀).isUnit, Int.cast_one]
      refine ⟨endCoordinate v z₀ (σ z₀) z, endMap_endCoordinate (σ z₀) h1 hzz, fun w hw => ?_, ?_,
        fun w hw => ?_⟩
      · have h3 := (abs_re_le_norm _).trans_lt
          ((mem_ball_iff_norm.1 hw).trans_le (min_le_left 1 (ε / (2 * Real.pi * |l z₀| + 1))))
        have h4 : |(σ z₀ : ℝ) * w.re - σ z₀ * (endCoordinate v z₀ (σ z₀) z).re| < 1 := by
          rwa [← mul_sub, abs_mul, hs, one_mul, ← sub_re]
        change R < σ z₀ * w.re
        linarith [(abs_lt.1 h4).1]
      · exact (norm_turn (l z₀) _).ge
      · refine (norm_turn_sub_le (l z₀) _ _).trans ?_
        rw [norm_turn, mul_one, ← sub_im]
        have h3 := (abs_im_le_norm _).trans
          ((mem_ball_iff_norm.1 hw).le.trans (min_le_right 1 (ε / (2 * Real.pi * |l z₀| + 1))))
        rw [le_div_iff₀ (by positivity)] at h3
        linarith [abs_nonneg (w - endCoordinate v z₀ (σ z₀) z).im]

/-- The size of a solution near a point. -/
private theorem exists_eventually_norm_le [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) {K : ℝ} (hK : 0 ≤ K) (z₀ : v.Domain) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 z₀, z ∈ v.interior → ∀ (r F c : ℝ) (B : v.Domain → ℂ →L[ℝ] ℂ)
      (f : v.Domain → ℂ), 0 < r → (∀ z ∈ v.interior, ‖B z‖ ≤ K) →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior → (∀ z ∈ v.interior, ‖f z‖ ≤ F) →
          (∀ z ∈ v.interior,
            ‖surfaceOperator v X (fun z => B z + r • (conjCLE : ℂ →L[ℝ] ℂ)) f z‖ ≤ c) →
              r * ‖f z‖ ≤ C * (c + F) + r / 2 * F := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_massive_on
  obtain ⟨Ψ, b, Ω, hΨ, U, hU, ρ, hρ, β, hβ, h1⟩ :=
    exists_isCoordinate_ball hX z₀ (ε := min 1 (1 / (2 * C))) (by positivity)
  refine ⟨2 * C * (1 + K) + C / (ρ * β), by positivity, ?_⟩
  filter_upwards [hU] with z hz hzi r F c B f hr hB hf hF hc
  obtain ⟨ζ, rfl, h2, h3, h4⟩ := h1 z hz hzi
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF _ hzi)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc _ hzi)
  have hb0 : 0 < ‖b ζ‖ := hβ.trans_le h3
  have h5 := h b (f ∘ Ψ) ζ r ρ (min 1 (1 / (2 * C)) * ‖b ζ‖) F (2 * ‖b ζ‖ * (c + K * F)) hr hρ
    (norm_pos_iff.1 hb0) ((hΨ.contDiffOn_comp hf).mono h2) h4
    (fun w hw => hF _ (hΨ.mem_interior (h2 hw))) fun w hw => ?_
  · have h6 : C * min 1 (1 / (2 * C)) ≤ 1 / 2 := by
      have h7 := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (2 * C))) hC.le
      rwa [show C * (1 / (2 * C)) = 1 / 2 by field_simp] at h7
    refine le_of_mul_le_mul_left ?_ hb0
    have h7 : C * (1 / ρ) * F ≤ ‖b ζ‖ * (C / (ρ * β) * F) := by
      have h8 : C * (1 / ρ) * F = β * (C / (ρ * β) * F) := by field_simp
      rw [h8]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ r * ‖b ζ‖ * F by positivity)
    have h9 : 0 ≤ ‖b ζ‖ * (2 * C * (K * c + F) + C / (ρ * β) * c) := by positivity
    rw [Function.comp_apply] at h5
    linarith
  · have hw' := h2 hw
    have h6 := hΨ.operator_eq (T := fun z => B z + r • (conjCLE : ℂ →L[ℝ] ℂ)) hw'
      ((hf.contMDiffAt (isOpen_punctured.mem_nhds (hΨ.mem_interior hw'))).mdifferentiableAt
        (by simp))
    have h7 : fderiv ℝ (f ∘ Ψ) w 1 + I * fderiv ℝ (f ∘ Ψ) w I + r * b w * conj ((f ∘ Ψ) w) =
        b w * (surfaceOperator v X (fun z => B z + r • (conjCLE : ℂ →L[ℝ] ℂ)) f (Ψ w) -
          B (Ψ w) (f (Ψ w))) := by
      rw [h6]
      simp
      ring
    rw [h7, norm_mul]
    refine mul_le_mul ?_ ((norm_sub_le _ _).trans (add_le_add (hc _ (hΨ.mem_interior hw')) ?_))
      (norm_nonneg _) (by positivity)
    · have h8 := norm_le_norm_add_norm_sub' (b w) (b ζ)
      have h9 := mul_le_mul_of_nonneg_right (min_le_left 1 (1 / (2 * C))) hb0.le
      linarith [h4 w hw]
    · exact ((B (Ψ w)).le_of_opNorm_le (hB _ (hΨ.mem_interior hw')) _).trans
        (mul_le_mul_of_nonneg_left (hF _ (hΨ.mem_interior hw')) hK)

/-- **The size of bounded solutions** on the punctured surface. -/
theorem exists_norm_le_of_surfaceOperator [CompactSpace v.Domain] [T1Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) (K : ℝ) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ≥ r₀, ∀ B : v.Domain → ℂ →L[ℝ] ℂ, (∀ z ∈ v.interior, ‖B z‖ ≤ K) →
      ∀ f : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior → (∃ F, ∀ z, ‖f z‖ ≤ F) →
        ∀ c : ℝ, (∀ z ∈ v.interior,
            ‖surfaceOperator v X (fun z => B z + r • (conjCLE : ℂ →L[ℝ] ℂ)) f z‖ ≤ c) →
          ∀ z ∈ v.interior, r * ‖f z‖ ≤ C * c := by
  choose D hD h1 using exists_eventually_norm_le hX (abs_nonneg K)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ h1
  set C := ∑ z ∈ t, D z with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun z _ => hD z
  refine ⟨4 * C, 4 * C + 1, by positivity, fun r hr B hB f hf ⟨F, hF⟩ c hc z hz => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hbdd : BddAbove (range fun z : v.interior => ‖f z‖) := ⟨F, forall_mem_range.2 fun z => hF z⟩
  set S := ⨆ z : v.interior, ‖f z‖ with hS
  have h2 (z) (hz : z ∈ v.interior) : ‖f z‖ ≤ S := le_ciSup hbdd ⟨z, hz⟩
  have h3 (z) (hz : z ∈ v.interior) : r * ‖f z‖ ≤ C * (c + S) + r / 2 * S := by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ z))
    refine (hzx hz r S c B f hr0 (fun z hz => (hB z hz).trans (le_abs_self K)) hf h2 hc).trans ?_
    gcongr
    · exact add_nonneg ((norm_nonneg _).trans (hc z hz)) ((norm_nonneg _).trans (h2 z hz))
    · exact Finset.single_le_sum (fun z _ => hD z) hx
  have : Nonempty v.interior := ⟨z, hz⟩
  have h4 : r * S ≤ C * (c + S) + r / 2 * S := by
    conv_lhs => rw [hS, Real.mul_iSup_of_nonneg hr0.le]
    exact ciSup_le fun z => h3 z z.2
  have h5 : 0 ≤ S := (norm_nonneg _).trans (h2 z hz)
  have h6 := mul_le_mul_of_nonneg_left (h2 z hz) hr0.le
  have h7 := mul_le_mul_of_nonneg_right hr h5
  linarith

end FarFloer.Taubes
