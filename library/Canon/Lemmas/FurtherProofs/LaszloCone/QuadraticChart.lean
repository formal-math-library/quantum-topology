/-
Charts in which moment maps are quadratic.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.TimeFlow

/-!
# Charts in which moment maps are quadratic

Let `Ω` be a two-form near the origin of a vector space that is nondegenerate there.  A function `f`
with `df = Ω (A w, ·)`, for a linear map `A`, is a moment map of the linear field `w ↦ A w`.  There
is one chart in which all these functions are quadratic: the vector field `ξ` with `Ω (ξ, ·) = λ`,
for the radial primitive `λ` of `Ω`, has `df (ξ) = f`, and the chart turns `ξ` into half of the
Euler field.  The form need not be closed.

## Main definition and result

* `LaszloCone.radialForm`: the radial primitive.
* `LaszloCone.exists_quadraticChart`: the chart.
-/

open Filter Topology Metric Set
open FurtherTheory.Faithful (contDiffAt_integral)
open scoped ContDiff

noncomputable section

namespace LaszloCone

universe u

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The multiples of a point of a ball by numbers of the unit interval. -/
theorem smul_mem_ball {r : ℝ} {w : W} (hw : w ∈ ball (0 : W) r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • w ∈ ball (0 : W) r := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw

/-- A weighted mean along the rays of a function that is smooth on a ball is smooth there. -/
theorem contDiffAt_rayMean {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : W → V} {r : ℝ}
    (hF : ∀ w ∈ ball (0 : W) r, ContDiffAt ℝ ∞ F w) (a : ℕ) {w : W} (hw : w ∈ ball (0 : W) r) :
    ContDiffAt ℝ ∞ (fun w => ∫ t in (0 : ℝ)..1, t ^ a • F (t • w)) w :=
  contDiffAt_integral (f := fun p : W × ℝ => p.2 ^ a • F (p.2 • p.1)) fun t ht =>
    (contDiffAt_snd.pow a).smul (ContDiffAt.comp (w, t) (g := F) (f := fun p : W × ℝ => p.2 • p.1)
      (hF _ (smul_mem_ball hw ht)) (contDiffAt_snd.smul contDiffAt_fst))

/-- The mean of a two-form along the rays, with the weight of the radial primitive: the primitive is
`v ↦ radialForm Ω w w v`. -/
def radialForm (Ω : W → W →L[ℝ] W →L[ℝ] ℝ) (w : W) : W →L[ℝ] W →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ 1 • Ω (t • w)

section Radial

variable {Ω : W → W →L[ℝ] W →L[ℝ] ℝ} {r : ℝ} (hΩ : ∀ w ∈ ball (0 : W) r, ContDiffAt ℝ ∞ Ω w)
include hΩ

/-- The radial form is smooth. -/
theorem contDiffAt_radialForm {w : W} (hw : w ∈ ball (0 : W) r) :
    ContDiffAt ℝ ∞ (radialForm Ω) w :=
  contDiffAt_rayMean hΩ 1 hw

/-- The values of the radial form. -/
theorem radialForm_apply {w : W} (hw : w ∈ ball (0 : W) r) (u v : W) :
    radialForm Ω w u v = ∫ t in (0 : ℝ)..1, t * Ω (t • w) u v := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 1 • Ω (t • w)) (Icc 0 1) := fun t ht =>
    ((continuousAt_id.pow 1).smul (ContinuousAt.comp (g := Ω) (f := fun t : ℝ => t • w)
      (hΩ _ (smul_mem_ball hw ht)).continuousAt (by fun_prop))).continuousWithinAt
  rw [radialForm, ContinuousLinearMap.intervalIntegral_apply
    (hc.intervalIntegrable_of_Icc zero_le_one), ContinuousLinearMap.intervalIntegral_apply
    ((hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one)]
  simp

/-- The value at the origin. -/
theorem radialForm_zero (hr : 0 < r) (u v : W) : radialForm Ω 0 u v = Ω 0 u v / 2 := by
  rw [radialForm_apply hΩ (mem_ball_self hr)]
  simp only [smul_zero, intervalIntegral.integral_mul_const, integral_id]
  ring

/-- The radial form is antisymmetric. -/
theorem radialForm_swap (halt : ∀ w ∈ ball (0 : W) r, ∀ u v, Ω w u v = -Ω w v u) {w : W}
    (hw : w ∈ ball (0 : W) r) (u v : W) : radialForm Ω w u v = -radialForm Ω w v u := by
  rw [radialForm_apply hΩ hw, radialForm_apply hΩ hw, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [halt _ (smul_mem_ball hw ht) u v, mul_neg]

/-- A linear isometry that preserves the form preserves the radial form. -/
theorem radialForm_map {k : W ≃ₗᵢ[ℝ] W}
    (hk : ∀ w ∈ ball (0 : W) r, ∀ u v, Ω (k w) (k u) (k v) = Ω w u v) {w : W}
    (hw : w ∈ ball (0 : W) r) (u v : W) :
    radialForm Ω (k w) (k u) (k v) = radialForm Ω w u v := by
  rw [radialForm_apply hΩ hw, radialForm_apply hΩ (by simpa using hw)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [← map_smul, hk _ (smul_mem_ball hw ht)]

/-- A moment map of a linear field in terms of the radial form. -/
theorem eq_radialForm_of_moment {f : W → ℝ} {A : W →L[ℝ] W} (h0 : f 0 = 0)
    (hf : ∀ w ∈ ball (0 : W) r, HasFDerivAt f (Ω w (A w)) w) {w : W} (hw : w ∈ ball (0 : W) r) :
    f w = radialForm Ω w (A w) w := by
  rw [radialForm_apply hΩ hw]
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f (t • w)) (t * Ω (t • w) (A w) w) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h2 := (hf _ (smul_mem_ball hw ht)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const w)
    simpa [Function.comp_def] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1, one_smul, zero_smul, h0, sub_zero]
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht => ?_
  exact (continuousAt_id.mul (((ContinuousAt.comp (g := Ω) (f := fun t : ℝ => t • w)
    (hΩ _ (smul_mem_ball hw ht)).continuousAt (by fun_prop)).clm_apply
      continuousAt_const).clm_apply continuousAt_const)).continuousWithinAt

end Radial

/-- A function near the origin that vanishes there is the value of a smooth family of linear
maps. -/
theorem eq_rayMean_fderiv {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : W → V} {r : ℝ} (hF : ∀ w ∈ ball (0 : W) r, ContDiffAt ℝ ∞ F w) (h0 : F 0 = 0) {w : W}
    (hw : w ∈ ball (0 : W) r) : F w = (∫ t in (0 : ℝ)..1, t ^ 0 • fderiv ℝ F (t • w)) w := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 0 • fderiv ℝ F (t • w)) (Icc 0 1) := fun t ht =>
    ((continuousAt_id.pow 0).smul (ContinuousAt.comp (g := fderiv ℝ F) (f := fun t : ℝ => t • w)
      ((hF _ (smul_mem_ball hw ht)).fderiv_right (m := ∞) le_rfl).continuousAt
        (by fun_prop))).continuousWithinAt
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable_of_Icc zero_le_one)]
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (t • w))
      ((t ^ 0 • fderiv ℝ F (t • w)) w) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h2 := ((hF _ (smul_mem_ball hw ht)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const w)
    simpa [Function.comp_def] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one), one_smul, zero_smul,
    h0, sub_zero]

/-- **The quadratic chart.**  Near a point where a two-form is nondegenerate, all moment maps of
linear fields are quadratic in one chart, which commutes with the linear isometries that preserve
the form. -/
theorem exists_quadraticChart [FiniteDimensional ℝ W] {Ω : W → W →L[ℝ] W →L[ℝ] ℝ} {r : ℝ}
    (hr : 0 < r) (hΩ : ∀ w ∈ ball (0 : W) r, ContDiffAt ℝ ∞ Ω w)
    (halt : ∀ w ∈ ball (0 : W) r, ∀ u v, Ω w u v = -Ω w v u) (hnd : ∀ u, Ω 0 u = 0 → u = 0) :
    ∃ Ψ : W → W, ContDiff ℝ ∞ Ψ ∧ Ψ 0 = 0 ∧ HasFDerivAt Ψ (ContinuousLinearMap.id ℝ W) 0 ∧
      ∀ᶠ v in 𝓝 0,
        (∀ k : W ≃ₗᵢ[ℝ] W, (∀ w ∈ ball (0 : W) r, ∀ u z, Ω (k w) (k u) (k z) = Ω w u z) →
          Ψ (k v) = k (Ψ v)) ∧
        ∀ (f : W → ℝ) (A : W →L[ℝ] W), f 0 = 0 →
          (∀ w ∈ ball (0 : W) r, HasFDerivAt f (Ω w (A w)) w) → f (Ψ v) = Ω 0 (A v) v / 2 := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  -- the form is nondegenerate near the origin
  obtain ⟨e, he⟩ : ∃ e : W ≃L[ℝ] (W →L[ℝ] ℝ), (e : W →L[ℝ] W →L[ℝ] ℝ) = Ω 0 := by
    have h1 : Module.finrank ℝ W = Module.finrank ℝ (W →L[ℝ] ℝ) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).finrank_eq]
      exact (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (Ω 0).toLinearMap
      ((injective_iff_map_eq_zero _).2 hnd) h1).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨r₁, hr₁, hr₁r, hinv⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ w ∈ ball (0 : W) r₁,
      ∃ e : W ≃L[ℝ] (W →L[ℝ] ℝ), (e : W →L[ℝ] W →L[ℝ] ℝ) = Ω w := by
    have h1 : Ω ⁻¹' range ((↑) : (W ≃L[ℝ] (W →L[ℝ] ℝ)) → W →L[ℝ] W →L[ℝ] ℝ) ∈ 𝓝 0 :=
      (hΩ 0 (mem_ball_self hr)).continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, he⟩)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨min ε r, lt_min hε hr, min_le_right _ _, fun w hw =>
      h2 (ball_subset_ball (min_le_left _ _) hw)⟩
  have hsub : ∀ {w : W}, w ∈ ball (0 : W) r₁ → w ∈ ball (0 : W) r := fun hw =>
    ball_subset_ball hr₁r hw
  -- twice the vector field is the Euler field plus `F w w`
  let F : W → W →L[ℝ] W := fun w =>
    (2 : ℝ) • (Ω w).inverse.comp (radialForm Ω w) - ContinuousLinearMap.id ℝ W
  have hF : ∀ w ∈ ball (0 : W) r₁, ContDiffAt ℝ ∞ F w := fun w hw => by
    obtain ⟨e, he⟩ := hinv w hw
    have h1 : ContDiffAt ℝ ∞ (fun w => (Ω w).inverse) w :=
      ContDiffAt.comp w (g := ContinuousLinearMap.inverse) (he ▸ contDiffAt_map_inverse e)
        (hΩ w (hsub hw))
    exact ((h1.clm_comp (contDiffAt_radialForm hΩ (hsub hw))).const_smul (2 : ℝ)).sub
      contDiffAt_const
  have hFΩ : ∀ w ∈ ball (0 : W) r₁, ∀ u v, Ω w (u + F w u) v = 2 * radialForm Ω w u v := by
    intro w hw u v
    obtain ⟨e, he⟩ := hinv w hw
    have h1 : u + F w u = (2 : ℝ) • e.symm (radialForm Ω w u) := by
      simp [F, ← he]
    rw [h1, map_smul, ← he]
    simp
  have hF0 : F 0 = 0 := ContinuousLinearMap.ext fun u => hnd _ (ContinuousLinearMap.ext fun v => by
    have h1 := hFΩ 0 (mem_ball_self hr₁) u v
    rw [radialForm_zero hΩ hr, map_add, add_apply] at h1
    show Ω 0 (F 0 u) v = 0
    linarith)
  let G : W → W →L[ℝ] W →L[ℝ] W := fun w => ∫ t in (0 : ℝ)..1, t ^ 0 • fderiv ℝ F (t • w)
  have hG : ∀ w ∈ ball (0 : W) r₁, ContDiffAt ℝ ∞ G w := fun w hw =>
    contDiffAt_rayMean (fun w hw => (hF w hw).fderiv_right (m := ∞) le_rfl) 0 hw
  have hFG : ∀ w ∈ ball (0 : W) r₁, F w = G w w := fun w hw => eq_rayMean_fderiv hF hF0 hw
  let Q : ℝ × W → W := fun p => G (p.1 • p.2) p.2 p.2
  have hQ : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ w ∈ ball (0 : W) (r₁ / 2), ContDiffAt ℝ ∞ Q (t, w) := by
    intro t ht w hw
    have h1 : t • w ∈ ball (0 : W) r₁ := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_smul, Real.norm_eq_abs]
      have h2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
      nlinarith [norm_nonneg w, abs_nonneg t]
    exact ((ContDiffAt.comp (t, w) (g := G) (f := fun p : ℝ × W => p.1 • p.2) (hG _ h1)
      (contDiffAt_fst.smul contDiffAt_snd)).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
  obtain ⟨β, hβ, hβ0, hβs, hβu⟩ := exists_timeFlow (half_pos hr₁) hQ fun t => by simp [Q]
  have hQF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b ∈ ball (0 : W) (r₁ / 2 / 3), t • Q (t, b) = F (t • b) b := by
    intro t ht b hb
    rw [hFG _ (smul_mem_ball (ball_subset_ball (by linarith) hb) ht)]
    simp [Q]
  -- the solutions are homogeneous
  have hscale : ∀ c, IsSolution Q (r₁ / 2 / 3) c → ∀ σ ∈ Icc (0 : ℝ) 1,
      β 1 (σ • c 0) = σ • c σ := by
    intro c hc σ hσ
    have h1 : IsSolution Q (r₁ / 2 / 3) fun t => σ • c (σ * t) := fun t ht => by
      have h2 : σ * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hσ.1 ht.1, mul_le_one₀ hσ.2 ht.1 ht.2⟩
      refine ⟨smul_mem_ball (hc _ h2).1 hσ, ?_⟩
      have h3 := ((hc _ h2).2.scomp t ((hasDerivAt_id t).const_mul σ)).const_smul σ
      refine h3.congr_deriv ?_
      simp [Q, smul_smul, mul_comm]
    have h2 := hβu _ h1 1 ⟨zero_le_one, le_rfl⟩
    simp only [mul_one, mul_zero] at h2
    exact h2.symm
  have hΨ : ContDiff ℝ ∞ (β 1) := hβ.comp (contDiff_const.prodMk contDiff_id)
  have hΨd : HasFDerivAt (β 1) (fderiv ℝ (β 1) 0) 0 :=
    (hΨ.differentiable (by simp) 0).hasFDerivAt
  refine ⟨β 1, hΨ, by simpa using hscale _ hβs.self_of_nhds 0 ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · -- the derivative at the origin
    refine hΨd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h1 : ∀ᶠ v in 𝓝 0, fderiv ℝ (β 1) 0 v = v := by
      filter_upwards [hβs] with v hv
      have h2 : HasDerivWithinAt (fun σ : ℝ => β 1 (σ • v)) (fderiv ℝ (β 1) 0 v) (Icc 0 1) 0 := by
        have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hΨd
          ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
        simpa [Function.comp_def] using h3.hasDerivWithinAt
      have h3 : HasDerivWithinAt (fun σ : ℝ => β 1 (σ • v)) v (Icc 0 1) 0 := by
        have h4 := ((hasDerivAt_id (0 : ℝ)).smul (hv 0 ⟨le_rfl, zero_le_one⟩).2).hasDerivWithinAt
          (s := Icc 0 1)
        refine (h4.congr (fun σ hσ => ?_) ?_).congr_deriv (by simp [hβ0])
        · have h5 := hscale _ hv σ hσ
          rw [hβ0] at h5
          exact h5
        · have h5 := hscale _ hv 0 ⟨le_rfl, zero_le_one⟩
          show β 1 ((0 : ℝ) • v) = (0 : ℝ) • β 0 v
          rw [hβ0] at h5 ⊢
          exact h5
      exact (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h2 h3
    obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, fderiv ℝ (β 1) 0 (s • v) = s • v ∧ s ≠ 0 := by
      have h2 : Tendsto (fun s : ℝ => s • v) (𝓝[≠] 0) (𝓝 0) :=
        ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)).mono_left
          nhdsWithin_le_nhds
      exact ((h2.eventually h1).and self_mem_nhdsWithin).exists
    rw [map_smul] at hs
    exact smul_right_injective W hs0 hs
  filter_upwards [hβs] with v hv
  refine ⟨fun k hk => ?_, fun f A hf0 hf => ?_⟩
  · -- the chart commutes with isometries
    have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ b ∈ ball (0 : W) (r₁ / 2 / 3), Q (t, k b) = k (Q (t, b)) := by
      intro t ht b hb
      have ht' := Ioc_subset_Icc_self ht
      have h2 := smul_mem_ball (ball_subset_ball (show r₁ / 2 / 3 ≤ r₁ by linarith) hb) ht'
      refine smul_right_injective W ht.1.ne' ((hQF t ht' (k b) (by simpa using hb)).trans
        (Eq.trans ?_ ((congrArg k (hQF t ht' b hb)).symm.trans (map_smul k t _))))
      rw [← map_smul]
      obtain ⟨e, he⟩ := hinv (k (t • b)) (by simpa [norm_smul] using h2)
      refine add_left_cancel (a := k b) (e.injective (ContinuousLinearMap.ext fun z => ?_))
      have h3 := hFΩ (k (t • b)) (by simpa [norm_smul] using h2) (k b) z
      obtain ⟨z, rfl⟩ := k.surjective z
      have h4 := hFΩ (t • b) h2 b z
      rw [← he] at h3
      refine h3.trans ?_
      rw [radialForm_map hΩ hk (hsub h2), ← h4, ← hk _ (hsub h2), ← he, map_add]
      rfl
    have h2 : IsSolution Q (r₁ / 2 / 3) fun t => k (β t v) := fun t ht => by
      refine ⟨by simpa using (hv t ht).1, ?_⟩
      have h3 : Q (t, k (β t v)) = k (Q (t, β t v)) := by
        rcases ht.1.eq_or_lt with rfl | h0
        · have hb := (hv 0 ht).1
          have hc : ∀ b ∈ ball (0 : W) (r₁ / 2 / 3),
              Tendsto (fun t => Q (t, b)) (𝓝[>] 0) (𝓝 (Q (0, b))) := fun b hb =>
            ((hQ 0 (by norm_num) b (ball_subset_ball (by linarith) hb)).continuousAt.comp
              (f := fun t : ℝ => (t, b)) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
          refine tendsto_nhds_unique (hc _ (by simpa using hb))
            (((k.continuous.tendsto _).comp (hc _ hb)).congr' ?_)
          filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using (h1 t ht _ hb).symm
        · exact h1 t ⟨h0, ht.2⟩ _ (hv t ht).1
      rw [h3]
      exact (k.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (hv t ht).2)
    have h3 := hβu _ h2 1 ⟨zero_le_one, le_rfl⟩
    simp only [hβ0] at h3
    exact h3.symm
  · -- moment maps are quadratic along the solutions
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • β t v ∈ ball (0 : W) r₁ := fun t ht =>
      smul_mem_ball (ball_subset_ball (by linarith) (hv t ht).1) ht
    let q : ℝ → ℝ := fun t => radialForm Ω (t • β t v) (A (β t v)) (β t v)
    have hq : ∀ t ∈ Icc (0 : ℝ) 1, f (t • β t v) = t ^ 2 * q t := fun t ht => by
      rw [eq_radialForm_of_moment hΩ hf0 hf (hsub (hmem t ht))]
      simp [q]
      ring
    have hqc : ContinuousOn q (Icc 0 1) := fun t ht => by
      have h1 := (hv t ht).2.continuousAt
      exact (((ContinuousAt.comp (g := radialForm Ω) (f := fun t => t • β t v)
        (contDiffAt_radialForm hΩ (hsub (hmem t ht))).continuousAt
          (continuousAt_id.smul h1)).clm_apply (A.continuous.continuousAt.comp h1)).clm_apply
            h1).continuousWithinAt
    have hqd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt q 0 t := fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      have h1 := (hf _ (hsub (hmem t ht'))).comp_hasDerivAt t
        ((hasDerivAt_id t).smul (hv t ht').2)
      have h2 : Ω (t • β t v) (A (t • β t v)) (id t • Q (t, β t v) + (1 : ℝ) • β t v) =
          2 * t * q t := by
        rw [id, hQF t ht' _ (hv t ht').1, one_smul, add_comm, halt _ (hsub (hmem t ht')),
          hFΩ _ (hmem t ht'), radialForm_swap hΩ halt (hsub (hmem t ht'))]
        simp [q]
        ring
      rw [h2] at h1
      have h3 := h1.div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht.1.ne')
      refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        show q s = f (s • β s v) / s ^ 2
        rw [hq s (Ioo_subset_Icc_self hs), mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.1.ne')]
      · rw [div_eq_zero_iff]
        left
        show 2 * t * q t * t ^ 2 - f (t • β t v) * _ = 0
        rw [hq t ht']
        simp
        ring
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope q (fun _ => 0) zero_lt_one hqc hqd
    have h1 := hq 1 ⟨zero_le_one, le_rfl⟩
    rw [sub_zero, div_one, eq_comm, sub_eq_zero] at hc
    rw [one_smul, one_pow, one_mul, hc] at h1
    rw [h1]
    simp [q, hβ0, radialForm_zero hΩ hr]

end LaszloCone

end
