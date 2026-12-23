/-
Families of gauges with the growth condition of Morrey's lemma near a point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Transition
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.MorreyGauge

/-!
# Tame families of gauges

Families of twisted gauges which are tame at a point are tame at its translates, and gauges in which
the connections are bounded are tame.

## Main results

* `FurtherProofs.PropertyP.IsTame.smul`: translates.
* `FurtherProofs.PropertyP.isTame_of_bounded`: bounded forms.
* `FurtherProofs.PropertyP.IsFrameChart.isTame`: growth in an adapted chart about another point.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {p p' : E₄ → M} {r r' : M → E₄} {R R' θ θ' : ℝ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- An element of the group of a twist carries charts to charts. -/
theorem IsFrameChart.exists_smul (h : IsFrameChart he p r R θ) (ht : IsTwist e q) (g : G) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ R ∧
      IsFrameChart he (fun y => g • p y) (fun x => r (g⁻¹ • x)) ρ θ := by
  have hg := ht.isFrameIdentification g
  set O := chartAt H (g • p 0) |>.source with hO
  have hcont : ContinuousAt (fun y => g • p y) 0 :=
    (ht.contMDiff_smul g).continuous.continuousAt.comp
      (h.contMDiffOn.continuousOn.continuousAt (ball_mem_nhds 0 h.pos))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds ((chartAt H (g • p 0)).open_source.mem_nhds (mem_chart_source H _)))
  have hρ : 0 < min ρ₀ R := lt_min hρ₀ h.pos
  have h' := h.mono hρ (min_le_right _ _)
  have himage : (fun y => g • p y) '' ball 0 (min ρ₀ R) =
      (fun x => g⁻¹ • x) ⁻¹' (p '' ball 0 (min ρ₀ R)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (inv_smul_smul g (p y)).symm⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, by simp only [hyx, smul_inv_smul]⟩
  have hcoeff : ∀ y ∈ ball (0 : E₄) (min ρ₀ R),
      frameCoeff he (fun y => g • p y) y = frameCoeff he p y := fun y hy => by
    have h1 : MDifferentiableAt 𝓘(ℝ, E₄) I p y :=
      (h'.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp y (hg.mdifferentiableAt (x := p y) (mem_univ _)) h1
    exact Matrix.ext fun i j => (congrArg (he.coeff i (g • p y)) (DFunLike.congr_fun h2
      (EuclideanSpace.single j 1))).trans (hg.coeff_mfderiv (mem_univ _) i _)
  refine ⟨min ρ₀ R, hρ, min_le_right _ _, hρ,
    (ht.contMDiff_smul g).comp_contMDiffOn h'.contMDiffOn, ?_, ?_,
    fun y hy => by rw [inv_smul_smul, h'.left_inv y hy], ⟨g • p 0, ?_⟩,
    fun y hy => hcoeff y hy ▸ h'.abs_sub_le y hy, fun y hy => hcoeff y hy ▸ h'.abs_det_sub_le y hy⟩
  · rw [himage]
    exact h'.contMDiffOn_inv.comp (ht.contMDiff_smul g⁻¹).contMDiffOn fun x hx => hx
  · rw [himage]
    exact h'.isOpen_image.preimage (ht.contMDiff_smul g⁻¹).continuous
  · rintro _ ⟨y, hy, rfl⟩
    exact hball (ball_subset_ball (min_le_left _ _) hy)

/-- The components of a form in an adapted chart are bounded by those in the frame. -/
theorem IsFrameChart.norm_formPullback_le (h : IsFrameChart he p r R θ) {y : E₄}
    (hy : y ∈ ball 0 R) {A : Fin 4 → M → ℍ[ℝ]} {K : ℝ} (hK : ∀ i, ‖A i (p y)‖ ≤ K) :
    ‖formPullback he p A y‖ ≤ 2 * (1 + 4 * θ) * K := by
  have h0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hθ : 0 ≤ θ := (abs_nonneg _).trans (h.abs_sub_le 0 (mem_ball_self h.pos) 0 0)
  have h1 : ∀ j, ‖formPullback he p A y (EuclideanSpace.single j 1)‖ ≤
      (1 + 4 * θ) * K := fun j => by
    have h2 := h.norm_formPullback_sub_le hy A j
    have h3 : ∑ i, ‖A i (p y)‖ ≤ 4 * K := (Finset.sum_le_sum fun i _ => hK i).trans_eq (by simp)
    have h4 := norm_le_norm_add_norm_sub' (formPullback he p A y (EuclideanSpace.single j 1))
      (A j (p y))
    have h5 := mul_le_mul_of_nonneg_left h3 hθ
    linarith [hK j]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (norm_sq_le_sum_single _).trans ((Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans_eq ?_)
  simp
  ring

variable {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]} {u v : κ → M → ℍ[ℝ]} {x : M}

/-- The growth condition holds on smaller sets. -/
theorem IsMorreyGauge.mono {A : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {D D' : Set E₄} {K : ℝ} {u : E₄ → ℍ[ℝ]}
    (h : IsMorreyGauge A D K u) (hD : D' ⊆ D) : IsMorreyGauge A D' K u :=
  ⟨h.contDiffOn.mono hD, fun x hx => h.norm_eq_one x (hD hx), fun x hx s hs =>
    (lintegral_mono_set (inter_subset_inter_left _ hD)).trans (h.growth x (hD hx) s hs)⟩

/-- The growth condition for functions and forms conjugated by a unit quaternion. -/
theorem IsMorreyGauge.conj {A B : E₄ → E₄ →L[ℝ] ℍ[ℝ]} {D : Set E₄} {K : ℝ} {u : E₄ → ℍ[ℝ]}
    (h : IsMorreyGauge A D K u) (hD : IsOpen D) {c : ℍ[ℝ]} (hc : ‖c‖ = 1)
    (hB : ∀ x ∈ D, ∀ v, B x v = c * A x v * c⁻¹) :
    IsMorreyGauge B D K fun x => c * u x * c⁻¹ := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by simp [hc])
  have h1 : ∀ {f : E₄ → ℍ[ℝ]} {y : E₄}, DifferentiableAt ℝ f y → ∀ v,
      fderiv ℝ (fun x => c * f x * c⁻¹) y v = c * fderiv ℝ f y v * c⁻¹ := fun {f y} hf v => by
    have h2 := ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] c c⁻¹).hasFDerivAt.comp y
      hf.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h2 v
  refine ⟨(contDiffOn_const.mul h.contDiffOn).mul contDiffOn_const, fun x hx => by
    simp [hc, h.norm_eq_one x hx], fun x hx s hs => (le_of_eq ?_).trans (h.growth x hx s hs)⟩
  refine setLIntegral_congr_fun (hD.measurableSet.inter measurableSet_closedBall) fun y hy => ?_
  have h2 : ∀ v, leftCovDeriv B (fun x => c * u x * c⁻¹) y v =
      c * leftCovDeriv A u y v * c⁻¹ := fun v => by
    rw [leftCovDeriv_apply, leftCovDeriv_apply, hB y hy.1, h1 ((h.contDiffOn.contDiffAt
      (hD.mem_nhds hy.1)).differentiableAt (by simp))]
    simp only [mul_add, add_mul, mul_assoc, inv_mul_cancel_left₀ hc0]
  have h3 : ‖leftCovDeriv B (fun x => c * u x * c⁻¹) y‖ = ‖leftCovDeriv A u y‖ := by
    have h4 : ∀ v, ‖leftCovDeriv B (fun x => c * u x * c⁻¹) y v‖ = ‖leftCovDeriv A u y v‖ :=
      fun v => by simp [h2, hc]
    refine le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (leftCovDeriv A u y)) fun v => ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (leftCovDeriv B _ y)) fun v => ?_)
    · exact (h4 v).trans_le (ContinuousLinearMap.le_opNorm _ v)
    · exact (h4 v).symm.trans_le (ContinuousLinearMap.le_opNorm _ v)
  show ‖leftCovDeriv B _ y‖ₑ ^ 2 = ‖leftCovDeriv A u y‖ₑ ^ 2
  rw [← ofReal_norm, ← ofReal_norm, h3]

/-- **Families of twisted gauges are tame at the translates of a point.** -/
theorem IsTame.smul (h : IsTame he l A u x) (ht : IsTwist e q) (hA : ∀ n, IsConnection I q (A n))
    (hu : ∀ n, IsTwisted q (u n)) (g : G) : IsTame he l A u (g • x) := by
  obtain ⟨p, r, R, θ, K, hp, rfl, hK, hun⟩ := h
  obtain ⟨ρ, hρ, hρR, hp'⟩ := hp.exists_smul ht g
  refine ⟨_, _, ρ, θ, K, hp', rfl, hK, hun.mono fun n hn => ?_⟩
  have h1 := (hn.mono (ball_subset_ball hρR)).conj isOpen_ball (ht.norm_eq_one g)
    (B := formPullback he (fun y => g • p y) (A n)) fun y hy v => formPullback_smul ht (hA n)
      ((hp.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds
        (ball_subset_ball hρR hy))).mdifferentiableAt (by simp)) g v
  refine h1.congr isOpen_ball (fun _ _ => rfl) fun y hy => ?_
  exact (hu n g (p y)).symm

/-- **Gauges in which the forms are bounded are tame.** -/
theorem isTame_of_bounded [I.Boundaryless] {U : Set M} (hU : U ∈ 𝓝 x) {K : ℝ}
    (hu : ∀ᶠ n in l, ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u n) y ∧ ‖u n y‖ = 1 ∧
      ∀ i, ‖gaugeTransform e (u n) (A n) i y‖ ≤ K) : IsTame he l A u x := by
  obtain ⟨p, r, R, hp, hpx, hpU⟩ := exists_isFrameChart he x hU one_pos
  set R' := min R 1
  set V := volume (closedBall (0 : E₄) 1) with hV
  have hV0 : V ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨p, r, R, 1, √(2 * V.toReal) * (10 * |K|), hp, hpx, by positivity, ?_⟩
  filter_upwards [hu] with n hn
  have hmem : ∀ y ∈ ball (0 : E₄) R, p y ∈ U := fun y hy => hpU (mem_image_of_mem p hy)
  have hpd : ∀ y ∈ ball (0 : E₄) R, ContMDiffAt 𝓘(ℝ, E₄) I ∞ p y := fun y hy =>
    hp.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)
  refine ⟨fun y hy => (((hn _ (hmem y hy)).1.comp y (hpd y hy)).contDiffAt).contDiffWithinAt,
    fun y hy => (hn _ (hmem y hy)).2.1, fun y hy s hs => ?_⟩
  have hb : ∀ z ∈ ball (0 : E₄) R, ‖leftCovDeriv (formPullback he p (A n)) (u n ∘ p) z‖ ≤
      10 * |K| := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hn _ (hmem z hz)
    rw [← norm_gaugeForm (u := u n ∘ p) (x := z) h2, ← formPullback_gaugeTransform
      ((hpd z hz).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))]
    refine (hp.norm_formPullback_le hz fun i => (h3 i).trans (le_abs_self K)).trans_eq ?_
    ring
  calc ∫⁻ z in ball 0 R ∩ closedBall y s,
        ‖leftCovDeriv (formPullback he p (A n)) (u n ∘ p) z‖ₑ ^ 2
      ≤ ∫⁻ z in ball 0 R ∩ closedBall y s, ENNReal.ofReal ((10 * |K|) ^ 2) := by
        refine setLIntegral_mono' (measurableSet_ball.inter measurableSet_closedBall)
          fun z hz => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb z hz.1) 2)
    _ ≤ ENNReal.ofReal ((10 * |K|) ^ 2) * (ENNReal.ofReal (s ^ 4) * V) := by
        rw [setLIntegral_const]
        gcongr
        refine (measure_mono inter_subset_right).trans_eq ?_
        rw [Measure.addHaar_closedBall' _ _ hs.1.le, finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal ((10 * |K|) ^ 2 * (s ^ 4 * V.toReal)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by have := hs.1; positivity),
          ENNReal.ofReal_toReal hV0]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
        rw [mul_pow _ (10 * |K|), Real.sq_sqrt (by positivity)]
        have h1 : s ^ 4 ≤ 2 * s ^ 3 := by
          have := pow_pos hs.1 3
          nlinarith [hs.2]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (10 * |K|)) h0)
        linarith

/-- **Growth in an adapted chart about another point.** -/
theorem IsFrameChart.isTame (h : IsFrameChart he p r R θ) {y : E₄} {s K : ℝ} (hs : 0 < s)
    (hK : 0 ≤ K) (hy : ball y s ⊆ ball 0 R) (hu : ∀ᶠ n in l,
      IsMorreyGauge (formPullback he p (A n)) (ball y s) K (u n ∘ p)) : IsTame he l A u (p y) := by
  have hyR : y ∈ ball 0 R := hy (mem_ball_self hs)
  have hR : 0 < R - ‖y‖ := by simpa using hyR
  set σ := min (min s (R - ‖y‖)) (1 / 2)
  have hσ : 0 < σ := lt_min (lt_min hs hR) (by norm_num)
  set ψ : E₄ → E₄ := fun z => y + z with hψ
  have hψd : ∀ z, HasFDerivAt ψ (ContinuousLinearMap.id ℝ E₄) z := fun z =>
    (hasFDerivAt_id z).const_add y
  have hm : MapsTo ψ (ball 0 σ) (ball y s) := fun z hz => by
    rw [mem_ball_iff_norm, hψ, add_sub_cancel_left]
    exact (mem_ball_zero_iff.1 hz).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨p ∘ ψ, _, σ, θ, √(1 ^ 5 / 1) * K, (h.translate hyR).mono hσ ((min_le_left _ _).trans
    (min_le_right _ _)), congrArg p (add_zero y), by positivity, hu.mono fun n hn => ?_⟩
  have h1 := hn.comp (ψ := ψ) isOpen_ball one_pos one_pos hσ
    (by linarith [min_le_right (min s (R - ‖y‖)) (1 / 2)])
    (contDiff_const.add contDiff_id).contDiffOn (add_right_injective y).injOn hm (fun z _ => by
      rw [(hψd z).fderiv]
      exact ContinuousLinearMap.norm_id_le) fun z _ => by
      rw [(hψd z).fderiv]
      exact (abs_eq_self.2 zero_le_one).symm.le.trans_eq (congrArg _ (LinearMap.det_id (M := E₄)
        (A := ℝ)).symm)
  refine h1.congr isOpen_ball (fun z hz => ?_) fun _ _ => rfl
  exact (formPullback_comp ((h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds
    (hy (hm hz)))).mdifferentiableAt (by simp)) (hψd z).differentiableAt).symm

end FurtherProofs.PropertyP
