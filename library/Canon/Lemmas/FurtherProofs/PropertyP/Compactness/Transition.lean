/-
Transition functions between local gauges of a family of connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Equicontinuous
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Shell

/-!
# Transition functions

A family of gauges is tame at a point if the forms of the connections in these gauges satisfy the
growth condition of Morrey's lemma near the point, with one constant.  The transition functions
between two such families are equicontinuous, so they converge along ultrafilters.

## Main definitions

* `FurtherProofs.PropertyP.IsTame he l A u x`: tame families of gauges.

## Main results

* `FurtherProofs.PropertyP.IsTame.exists_eventually_norm_sub_le`: transition functions are
  equicontinuous.
* `FurtherProofs.PropertyP.exists_forall_norm_transition_sub_le`: they converge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- The covariant derivative after a change of coordinates. -/
theorem leftCovDeriv_comp {A : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {u : E₄ → ℍ[ℝ]} {ψ : E₄ → E₄} {y : E₄}
    (hu : DifferentiableAt ℝ u (ψ y)) (hψ : DifferentiableAt ℝ ψ y) :
    leftCovDeriv (fun z => (A (ψ z)).comp (fderiv ℝ ψ z)) (u ∘ ψ) y =
      (leftCovDeriv A u (ψ y)).comp (fderiv ℝ ψ y) := by
  ext1 w
  rw [leftCovDeriv_apply, fderiv_comp y hu hψ]
  rfl

/-- The growth condition only depends on the values on the set. -/
theorem IsMorreyGauge.congr {A B : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {D : Set E₄} {K : ℝ} {u v : E₄ → ℍ[ℝ]}
    (h : IsMorreyGauge A D K u) (hD : IsOpen D) (hA : ∀ x ∈ D, A x = B x)
    (hu : ∀ x ∈ D, u x = v x) : IsMorreyGauge B D K v := by
  refine ⟨h.contDiffOn.congr fun x hx => (hu x hx).symm, fun x hx => hu x hx ▸ h.norm_eq_one x hx,
    fun x hx s hs => (le_of_eq ?_).trans (h.growth x hx s hs)⟩
  refine setLIntegral_congr_fun (hD.measurableSet.inter measurableSet_closedBall) fun y hy => ?_
  have h1 : v =ᶠ[𝓝 y] u := by
    filter_upwards [hD.mem_nhds hy.1] with z hz
    exact (hu z hz).symm
  simp only [leftCovDeriv, h1.fderiv_eq, h1.eq_of_nhds, hA y hy.1]

/-- **The growth condition after a change of coordinates.** -/
theorem IsMorreyGauge.comp {A : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {D : Set E₄} {K : ℝ} {u : E₄ → ℍ[ℝ]}
    (h : IsMorreyGauge A D K u) (hD : IsOpen D) {ψ : E₄ → E₄} {ρ L c : ℝ} (hc : 0 < c)
    (hL : 0 < L) (hρ : 0 < ρ) (hρL : 2 * ρ * L < 2) (hψ : ContDiffOn ℝ ∞ ψ (ball 0 ρ))
    (hinj : InjOn ψ (ball 0 ρ)) (hm : MapsTo ψ (ball 0 ρ) D)
    (hdL : ∀ y ∈ ball 0 ρ, ‖fderiv ℝ ψ y‖ ≤ L) (hdc : ∀ y ∈ ball 0 ρ, c ≤ |(fderiv ℝ ψ y).det|) :
    IsMorreyGauge (fun z => (A (ψ z)).comp (fderiv ℝ ψ z)) (ball 0 ρ)
      (√(L ^ 5 / c) * K) (u ∘ ψ) := by
  have hd : ∀ y ∈ ball (0 : E₄) ρ, DifferentiableAt ℝ ψ y := fun y hy =>
    (hψ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  refine ⟨h.contDiffOn.comp hψ hm, fun y hy => h.norm_eq_one _ (hm hy), fun y hy s hs => ?_⟩
  set B := ball (0 : E₄) ρ ∩ closedBall y s with hB
  set s' := min s (2 * ρ) with hs'
  have hs'0 : 0 < s' := lt_min hs.1 (by positivity)
  have hBm : MeasurableSet B := measurableSet_ball.inter measurableSet_closedBall
  have hlip : ∀ z ∈ B, ψ z ∈ D ∩ closedBall (ψ y) (L * s') := fun z hz => by
    refine ⟨hm hz.1, ?_⟩
    have h1 := (convex_ball (0 : E₄) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun w hw => hd w hw) hdL hy hz.1
    rw [mem_closedBall_iff_norm]
    refine h1.trans (mul_le_mul_of_nonneg_left (le_min (mem_closedBall_iff_norm.1 hz.2) ?_) hL.le)
    have h2 := mem_ball_zero_iff.1 hy
    have h3 := mem_ball_zero_iff.1 hz.1
    linarith [norm_sub_le z y]
  set N : E₄ → ℝ≥0∞ := fun x => ‖leftCovDeriv A u x‖ₑ ^ 2
  calc ∫⁻ z in B, ‖leftCovDeriv (fun z => (A (ψ z)).comp (fderiv ℝ ψ z)) (u ∘ ψ) z‖ₑ ^ 2
      ≤ ∫⁻ z in B, ENNReal.ofReal (L ^ 2 / c) *
          (ENNReal.ofReal |(fderiv ℝ ψ z).det| * N (ψ z)) := by
        refine setLIntegral_mono' hBm fun z hz => ?_
        have hu : DifferentiableAt ℝ u (ψ z) :=
          (h.contDiffOn.contDiffAt (hD.mem_nhds (hm hz.1))).differentiableAt (by simp)
        rw [leftCovDeriv_comp hu (hd z hz.1), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have h1 : ‖(leftCovDeriv A u (ψ z)).comp (fderiv ℝ ψ z)‖ ^ 2 ≤
            L ^ 2 / c * |(fderiv ℝ ψ z).det| * ‖leftCovDeriv A u (ψ z)‖ ^ 2 := by
          calc _ ≤ (‖leftCovDeriv A u (ψ z)‖ * L) ^ 2 := by
                gcongr
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (hdL z hz.1) (norm_nonneg _))
            _ = L ^ 2 / c * c * ‖leftCovDeriv A u (ψ z)‖ ^ 2 := by
                field_simp
            _ ≤ _ := by
                gcongr
                exact hdc z hz.1
        simp only [N]
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (L ^ 2 / c) * ∫⁻ x in ψ '' B, N x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBm
            (fun z hz => (hd z hz.1).hasFDerivAt.hasFDerivWithinAt) (hinj.mono inter_subset_left)]
    _ ≤ ENNReal.ofReal (L ^ 2 / c) * ENNReal.ofReal (K ^ 2 * (L * s') ^ 3) := by
        gcongr
        refine (lintegral_mono_set (image_subset_iff.2 hlip)).trans
          (h.growth _ (hm hy) _ ⟨by positivity, ?_⟩)
        calc L * s' ≤ L * (2 * ρ) := by gcongr; exact min_le_right _ _
          _ < 2 := by linarith
    _ ≤ ENNReal.ofReal ((√(L ^ 5 / c) * K) ^ 2 * s ^ 3) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow _ K, Real.sq_sqrt (by positivity)]
        calc L ^ 2 / c * (K ^ 2 * (L * s') ^ 3) = L ^ 5 / c * K ^ 2 * s' ^ 3 := by ring
          _ ≤ _ := by
            gcongr
            exact min_le_left _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {p p' : E₄ → M} {r r' : M → E₄} {R R' θ θ' : ℝ}

/-- **The growth condition in another chart.** -/
theorem IsFrameChart.exists_isMorreyGauge (h : IsFrameChart he p r R θ)
    (h' : IsFrameChart he p' r' R' θ') (h0 : p 0 = p' 0) :
    ∃ (ρ C : ℝ), 0 < ρ ∧ ρ ≤ R' ∧ 0 ≤ C ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (u : M → ℍ[ℝ]) (K : ℝ),
      IsMorreyGauge (formPullback he p A) (ball 0 R) K (u ∘ p) →
        IsMorreyGauge (formPullback he p' A) (ball 0 ρ) (C * K) (u ∘ p') := by
  set ψ := r ∘ p' with hψ
  have hp'0 : p' 0 ∈ p '' ball 0 R := ⟨0, mem_ball_self h.pos, h0⟩
  set O := ball (0 : E₄) R' ∩ p' ⁻¹' (p '' ball 0 R) with hO
  have hOo : IsOpen O := h'.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball
    h.isOpen_image
  have h0O : (0 : E₄) ∈ O := ⟨mem_ball_self h'.pos, hp'0⟩
  have hψd : ContDiffOn ℝ ∞ ψ O := (h.contMDiffOn_inv.comp (h'.contMDiffOn.mono inter_subset_left)
    fun y hy => hy.2).contDiffOn
  have hpψ : ∀ y ∈ O, ψ y ∈ ball 0 R ∧ p (ψ y) = p' y := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hy.2
    rw [hψ, Function.comp_apply, ← hzy, h.left_inv z hz]
    exact ⟨hz, rfl⟩
  have hinj : InjOn ψ O := fun y hy z hz hyz => by
    rw [← h'.left_inv y hy.1, ← (hpψ y hy).2, hyz, (hpψ z hz).2, h'.left_inv z hz.1]
  have hψ0 : ψ 0 = 0 := by
    rw [hψ, Function.comp_apply, ← h0, h.left_inv 0 (mem_ball_self h.pos)]
  have hdet : (fderiv ℝ ψ 0).det ≠ 0 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E₄) I p (ψ 0) := (h.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds (hpψ 0 h0O).1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ, E₄) r' (p (ψ 0)) := by
      rw [(hpψ 0 h0O).2]
      exact (h'.contMDiffOn_inv.contMDiffAt (h'.isOpen_image.mem_nhds
        (mem_image_of_mem p' (mem_ball_self h'.pos)))).mdifferentiableAt (by simp)
    have h3 : (r' ∘ p) ∘ ψ =ᶠ[𝓝 0] id := by
      filter_upwards [hOo.mem_nhds h0O] with y hy
      rw [Function.comp_apply, Function.comp_apply, (hpψ y hy).2, h'.left_inv y hy.1, id]
    have h4 := fderiv_comp 0 (mdifferentiableAt_iff_differentiableAt.1 (h2.comp (ψ 0) h1))
      ((hψd.contDiffAt (hOo.mem_nhds h0O)).differentiableAt (by simp))
    rw [h3.fderiv_eq, fderiv_id] at h4
    intro h5
    have h6 := congrArg ContinuousLinearMap.det h4
    have h7 : ((fderiv ℝ (r' ∘ p) (ψ 0)).comp (fderiv ℝ ψ 0)).det =
        (fderiv ℝ (r' ∘ p) (ψ 0)).det * (fderiv ℝ ψ 0).det := LinearMap.det_comp _ _
    rw [h7, h5, mul_zero] at h6
    exact one_ne_zero ((LinearMap.det_id (M := E₄) (A := ℝ)).symm.trans h6)
  have hcont : ContinuousAt (fderiv ℝ ψ) 0 :=
    (hψd.continuousOn_fderiv_of_isOpen hOo (by simp)).continuousAt (hOo.mem_nhds h0O)
  set L := ‖fderiv ℝ ψ 0‖ + 1
  set c := |(fderiv ℝ ψ 0).det| / 2
  have hc : 0 < c := by
    have := abs_pos.2 hdet
    positivity
  have hL : 0 < L := by positivity
  have hev : ∀ᶠ y in 𝓝 (0 : E₄), y ∈ O ∧ ‖fderiv ℝ ψ y‖ < L ∧ c < |(fderiv ℝ ψ y).det| := by
    refine (hOo.eventually_mem h0O).and ((hcont.norm.eventually_lt continuousAt_const ?_).and
      (continuousAt_const.eventually_lt
        ((ContinuousLinearMap.continuous_det.continuousAt.comp hcont).abs) ?_))
    · exact lt_add_one _
    · exact half_lt_self (abs_pos.2 hdet)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 hev
  set ρ := min (min ρ₀ R') (1 / (2 * L))
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ h'.pos) (by positivity)
  have hsub : ball (0 : E₄) ρ ⊆ ball 0 ρ₀ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hρL : 2 * ρ * L < 2 := by
    have h1 : ρ ≤ 1 / (2 * L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨ρ, √(L ^ 5 / c), hρ, (min_le_left _ _).trans (min_le_right _ _), by positivity,
    fun A u K hK => ?_⟩
  have key := hK.comp isOpen_ball hc hL hρ hρL (hψd.mono fun y hy => (hball (hsub hy)).1)
    (hinj.mono fun y hy => (hball (hsub hy)).1) (fun y hy => (hpψ y (hball (hsub hy)).1).1)
    (fun y hy => (hball (hsub hy)).2.1.le) fun y hy => (hball (hsub hy)).2.2.le
  refine key.congr isOpen_ball (fun y hy => ?_) fun y hy => ?_
  · have hyO := (hball (hsub hy)).1
    have h1 : p' =ᶠ[𝓝 y] p ∘ ψ := by
      filter_upwards [hOo.mem_nhds hyO] with z hz
      exact (hpψ z hz).2.symm
    rw [formPullback_congr h1, formPullback_comp]
    · exact (h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hpψ y hyO).1)).mdifferentiableAt
        (by simp)
    · exact (hψd.contDiffAt (hOo.mem_nhds hyO)).differentiableAt (by simp)
  · show u (p (ψ y)) = u (p' y)
    rw [(hpψ y (hball (hsub hy)).1).2]

variable {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]} {u v : κ → M → ℍ[ℝ]} {x : M}

variable (he l A u x) in
/-- In the gauges `u n` the forms `A n` satisfy the growth condition of Morrey's lemma near the
point `x`, with one constant for all `n` along the filter `l`. -/
def IsTame : Prop :=
  ∃ (p : E₄ → M) (r : M → E₄) (R θ K : ℝ), IsFrameChart he p r R θ ∧ p 0 = x ∧ 0 ≤ K ∧
    ∀ᶠ n in l, IsMorreyGauge (formPullback he p (A n)) (ball 0 R) K (u n ∘ p)

set_option maxSynthPendingDepth 3 in
/-- **The transition functions between tame families of gauges are equicontinuous.** -/
theorem IsTame.exists_eventually_norm_sub_le [BoundarylessManifold I M] (hu : IsTame he l A u x)
    (hv : IsTame he l A v x) (hA : ∀ n i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A n i))
    (hre : ∀ n i y, (A n i y).re = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ U,
      ‖star (u n y) * v n y - star (u n x) * v n x‖ ≤ ε := by
  obtain ⟨p, r, R, θ, K, hp, hpx, hK, hun⟩ := hu
  obtain ⟨p', r', R', θ', K', hp', hp'x, hK', hvn⟩ := hv
  obtain ⟨ρ₀, C, hρ₀, hρR, hC, hchange⟩ := hp'.exists_isMorreyGauge hp (hp'x.trans hpx.symm)
  obtain ⟨C₁, hC₁, hmorrey⟩ := exists_norm_sub_le_of_growth ℍ[ℝ]
  set ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  set K₁ := max K (C * K')
  have hK₁ : 0 ≤ K₁ := hK.trans (le_max_left _ _)
  set D := ball (0 : E₄) ρ with hD
  have hD₀ : D ⊆ ball 0 ρ₀ := ball_subset_ball (min_le_left _ _)
  have hDR : D ⊆ ball 0 R := hD₀.trans (ball_subset_ball hρR)
  have hstar : StarModule ℝ ℍ[ℝ] :=
    ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  have key : ∀ᶠ n in l, ∀ y ∈ D,
      ‖star (u n (p y)) * v n (p y) - star (u n x) * v n x‖ ≤ C₁ * (2 * K₁) * √‖y‖ := by
    filter_upwards [hun, hvn] with n hu hv y hy
    replace hv := hchange (A n) (v n) K' hv
    have hAc : ContDiffOn ℝ ∞ (formPullback he p (A n)) (ball 0 R) :=
      contDiffOn_formPullback isOpen_ball hp.contMDiffOn (hA n)
    have hud : ContDiffOn ℝ ∞ (u n ∘ p) D := hu.contDiffOn.mono hDR
    have hvd : ContDiffOn ℝ ∞ (v n ∘ p) D := hv.contDiffOn.mono hD₀
    have hg : ContDiffOn ℝ 1 (fun y => star ((u n ∘ p) y) * (v n ∘ p) y) D :=
      ((starL' ℝ (A := ℍ[ℝ])).contDiff.comp_contDiffOn (hud.of_le (by simp))).mul
        (hvd.of_le (by simp))
    have h0 := hmorrey (x := y) (y := 0) (K := 2 * K₁) isOpen_ball hg ?_ (by positivity) ?_
    · simpa [hpx] using h0
    · intro z hz
      have hy' := mem_ball_zero_iff.1 hy
      rw [mem_closedBall_iff_norm, dist_zero_right] at hz
      rw [mem_ball_zero_iff]
      have h1 : ‖midpoint ℝ y 0‖ = ‖y‖ / 2 := by
        rw [midpoint_eq_smul_add, add_zero, norm_smul]
        simp [div_eq_inv_mul]
      linarith [norm_le_norm_add_norm_sub' z (midpoint ℝ y 0)]
    · intro z hz s hs
      have hzD : z ∈ D := by
        rcases hz with rfl | rfl
        · exact hy
        · exact mem_ball_self hρ
      have hs2 : s ∈ Ioo (0 : ℝ) 2 := by
        refine ⟨hs.1, ?_⟩
        have h1 := hs.2
        have h2 := mem_ball_zero_iff.1 hy
        rw [dist_zero_right] at h1
        linarith [min_le_right ρ₀ 1]
      have hS : MeasurableSet (D ∩ closedBall z s) :=
        measurableSet_ball.inter measurableSet_closedBall
      have hm : AEMeasurable (fun y => ‖leftCovDeriv (formPullback he p (A n)) (u n ∘ p) y‖ₑ ^ 2)
          (volume.restrict (D ∩ closedBall z s)) := by
        have h1 := continuousOn_leftCovDeriv isOpen_ball (hAc.continuousOn.mono hDR)
          (hud.of_le (by simp))
        exact (h1.mono inter_subset_left).enorm.aemeasurable hS |>.pow_const 2
      calc ∫⁻ y in D ∩ closedBall z s, ‖fderiv ℝ (fun y => star ((u n ∘ p) y) * (v n ∘ p) y) y‖ₑ ^ 2
          ≤ ∫⁻ y in D ∩ closedBall z s,
              2 * ‖leftCovDeriv (formPullback he p (A n)) (u n ∘ p) y‖ₑ ^ 2 +
                2 * ‖leftCovDeriv (formPullback he p (A n)) (v n ∘ p) y‖ₑ ^ 2 := by
            refine setLIntegral_mono' hS fun y hy => enorm_fderiv_star_mul_sq_le
              (re_formPullback (hre n)) ?_ ?_ (hu.norm_eq_one y (hDR hy.1))
              (hv.norm_eq_one y (hD₀ hy.1))
            · exact (hud.contDiffAt (isOpen_ball.mem_nhds hy.1)).differentiableAt (by simp)
            · exact (hvd.contDiffAt (isOpen_ball.mem_nhds hy.1)).differentiableAt (by simp)
        _ = 2 * (∫⁻ y in D ∩ closedBall z s,
              ‖leftCovDeriv (formPullback he p (A n)) (u n ∘ p) y‖ₑ ^ 2) +
            2 * ∫⁻ y in D ∩ closedBall z s,
              ‖leftCovDeriv (formPullback he p (A n)) (v n ∘ p) y‖ₑ ^ 2 := by
            rw [lintegral_add_left' (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        _ ≤ 2 * ENNReal.ofReal (K₁ ^ 2 * s ^ 3) + 2 * ENNReal.ofReal (K₁ ^ 2 * s ^ 3) := by
            have hs0 := hs2.1.le
            gcongr
            · refine (lintegral_mono_set (inter_subset_inter_left _ hDR)).trans
                ((hu.growth z (hDR hzD) s hs2).trans (ENNReal.ofReal_le_ofReal ?_))
              gcongr
              exact le_max_left _ _
            · refine (lintegral_mono_set (inter_subset_inter_left _ hD₀)).trans
                ((hv.growth z (hD₀ hzD) s hs2).trans (ENNReal.ofReal_le_ofReal ?_))
              gcongr
              exact le_max_right _ _
        _ = _ := by
            have := hs2.1
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  -- a small neighbourhood
  set δ := (ε / (C₁ * (2 * K₁) + 1)) ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hmin : 0 < min ρ δ := lt_min hρ hδ0
  refine ⟨p '' ball 0 (min ρ δ), (hp.mono hmin ((min_le_left _ _).trans
    ((min_le_left _ _).trans hρR))).isOpen_image.mem_nhds ⟨0, mem_ball_self hmin, hpx⟩, ?_⟩
  filter_upwards [key] with n hn
  rintro _ ⟨y, hy, rfl⟩
  refine (hn y (ball_subset_ball (min_le_left _ _) hy)).trans ?_
  have h1 : √‖y‖ ≤ ε / (C₁ * (2 * K₁) + 1) := by
    rw [Real.sqrt_le_left (by positivity), ← hδ]
    exact (mem_ball_zero_iff.1 hy).le.trans (min_le_right _ _)
  calc C₁ * (2 * K₁) * √‖y‖ ≤ (C₁ * (2 * K₁) + 1) * (ε / (C₁ * (2 * K₁) + 1)) := by
        gcongr
        linarith
    _ = ε := by
        field_simp

/-- Tame gauges have values in the unit quaternions at the point. -/
theorem IsTame.norm_eq_one (hu : IsTame he l A u x) : ∀ᶠ n in l, ‖u n x‖ = 1 := by
  obtain ⟨p, r, R, θ, K, hp, rfl, -, hun⟩ := hu
  exact hun.mono fun n hn => hn.norm_eq_one 0 (mem_ball_self hp.pos)

/-- **The transition functions between tame families of gauges converge** uniformly on compact sets
along ultrafilters. -/
theorem exists_forall_norm_transition_sub_le [BoundarylessManifold I M] {l : Ultrafilter κ}
    {K : Set M} (hK : IsCompact K) (hu : ∀ x ∈ K, IsTame he l A u x)
    (hv : ∀ x ∈ K, IsTame he l A v x) (hA : ∀ n i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A n i))
    (hre : ∀ n i y, (A n i y).re = 0) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ x ∈ K,
      ‖star (u m x) * v m x - star (u n x) * v n x‖ ≤ ε := by
  obtain ⟨g₀, hg₀⟩ := exists_tendstoLocallyUniformlyOn (l := l) (O := K)
    (g := fun n x => star (u n x) * v n x) (0 : ℍ[ℝ]) (C := 1) (fun x hx => by
      filter_upwards [(hu x hx).norm_eq_one, (hv x hx).norm_eq_one] with n h1 h2
      simp [h1, h2]) fun x hx ε hε => by
        obtain ⟨U, hU, h⟩ := (hu x hx).exists_eventually_norm_sub_le (hv x hx) hA hre hε
        exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h.mono fun n hn y hy => by
          rw [dist_eq_norm]
          exact hn y hy⟩
  have h1 := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 hg₀) (ε / 2) (by positivity)
  refine ⟨_, h1, fun m hm n hn x hx => ?_⟩
  have h2 := hm x hx
  have h3 := hn x hx
  rw [dist_eq_norm] at h2 h3
  rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g₀ x) _).trans (by linarith)

end FurtherProofs.PropertyP
