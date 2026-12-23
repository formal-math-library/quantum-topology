/-
Connections which are cut off near an orbit, with the perturbed equation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cut
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Fill
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FillPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece

/-!
# Cutting off near an orbit

A connection which has little energy on a shell about a point is changed on the ball, so that little
energy is left there and the error of the perturbed equation grows only little.

## Main result

* `FurtherProofs.PropertyP.exists_isCut_of_shell`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {p : E₄ → M} {r : M → E₄} {R θ ρ s : ℝ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {X : M → ℝ} {V : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- The energy of the new connection at a point. -/
theorem IsHoleGauge.energyDensity_cutTransform_le (h : IsHoleGauge I p ρ q X V) (hρ : 0 < ρ)
    (x : M) : energyDensity he (cutTransform e X V A) x ≤
      2 * (X x ^ 2 * energyDensity he A x) + 2 * ∑ i : Fin 3, (‖cutError he X V A 0 i.succ x‖ ^ 2 +
        ‖cutError he X V A (i + 1).succ (i + 2).succ x‖ ^ 2) := by
  have h1 (i j : Fin 4) : ‖curvature he (cutTransform e X V A) i j x‖ ^ 2 ≤
      2 * (X x ^ 2 * ‖curvature he A i j x‖ ^ 2) + 2 * ‖cutError he X V A i j x‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h.norm_curvature_cutTransform_le hρ i j x) 2).trans ?_
    refine add_sq_le.trans_eq ?_
    ring
  simp only [energyDensity, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (add_le_add (h1 _ _) (h1 _ _)).trans_eq ?_
  ring

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [Fintype G]

/-- **The energy of the new connection** near the orbit. -/
theorem IsHoleGauge.lintegral_energyDensity_le (h : IsHoleGauge I p ρ q X V) (ht : IsTwist e q)
    (hp : IsFrameChart he p r R θ) (hρ : 0 < ρ) (hsR : s < R) (hA : IsConnection I q A) {δ : ℝ≥0∞}
    (hδ : ∀ i j, eLpNorm (cutError he X V A i j) 2 (frameVolume e) ≤ δ) :
    ∫⁻ x in ⋃ g : G, (fun y => g • y) '' (p '' closedBall 0 s),
        ENNReal.ofReal (energyDensity he (cutTransform e X V A) x) ∂frameVolume e ≤
      Fintype.card G * (2 * ∫⁻ x in p '' (ball 0 s \ closedBall 0 (ρ / 2)),
        ENNReal.ofReal (energyDensity he A x) ∂frameVolume e + 12 * δ ^ 2) := by
  have hsub := closedBall_subset_ball (x := (0 : E₄)) hsR
  have hZ : IsCompact (p '' closedBall 0 s) := (isCompact_closedBall _ _).image_of_continuousOn
    (hp.contMDiffOn.continuousOn.mono hsub)
  have hA' := h.isConnection ht hp hρ hA
  have hm (i j : Fin 4) : Measurable fun x => ‖cutError he X V A i j x‖ₑ ^ 2 :=
    (h.continuous_cutError ht hp hρ hA i j).enorm.measurable.pow_const 2
  have hm' (i j k l : Fin 4) : Measurable fun x =>
      ‖cutError he X V A i j x‖ₑ ^ 2 + ‖cutError he X V A k l x‖ₑ ^ 2 := (hm i j).add (hm k l)
  have h1 (i j : Fin 4) : ∫⁻ x in p '' closedBall 0 s, ‖cutError he X V A i j x‖ₑ ^ 2
      ∂frameVolume e ≤ δ ^ 2 := by
    refine setLIntegral_le_lintegral _ _ |>.trans ?_
    rw [← eLpNorm_pow_eq_lintegral, Nat.cast_ofNat]
    exact pow_le_pow_left' (hδ i j) 2
  have h2 : ∫⁻ x in p '' closedBall 0 s, ENNReal.ofReal (X x ^ 2 * energyDensity he A x)
      ∂frameVolume e ≤ ∫⁻ x in p '' (ball 0 s \ closedBall 0 (ρ / 2)),
        ENNReal.ofReal (energyDensity he A x) ∂frameVolume e := by
    have h4 : p '' closedBall 0 s ⊆ p '' (ball 0 s \ closedBall 0 (ρ / 2)) ∪
        (p '' sphere 0 s ∪ X ⁻¹' {0}) := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases h5 : y ∈ closedBall 0 (ρ / 2)
      · exact .inr (.inr (h.eq_zero y (mem_closedBall_zero_iff.1 h5)))
      · rcases (mem_closedBall.1 hy).lt_or_eq with h6 | h6
        exacts [.inl ⟨y, ⟨h6, h5⟩, rfl⟩, .inr (.inl ⟨y, h6, rfl⟩)]
    have h5 : frameVolume e (p '' sphere 0 s) = 0 := by
      have h6 := (hp.frameVolume_image_le isClosed_sphere.measurableSet
        (sphere_subset_closedBall.trans hsub)).1
      rwa [Measure.addHaar_sphere, mul_zero, nonpos_iff_eq_zero] at h6
    have h6 : ∫⁻ x in p '' sphere 0 s ∪ X ⁻¹' {0},
        ENNReal.ofReal (X x ^ 2 * energyDensity he A x) ∂frameVolume e = 0 := by
      refine nonpos_iff_eq_zero.1 ((lintegral_union_le _ _ _).trans_eq ?_)
      rw [setLIntegral_measure_zero _ _ h5, zero_add, setLIntegral_eq_zero
        (isClosed_singleton.preimage h.contMDiff.continuous).measurableSet]
      intro x hx
      simp [mem_singleton_iff.1 hx]
    refine (lintegral_mono_set h4).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [h6, add_zero]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_left (energyDensity_nonneg he A x)
      (pow_le_one₀ (h.mem_Icc x).1 (h.mem_Icc x).2)
  have h3 := ht.eLpNorm_iUnion_smul_le hZ.isClosed.measurableSet
    (f := energyDensity he (cutTransform e X V A))
    (fun g x _ => congrArg norm (hA'.energyDensity_smul ht g x)) le_rfl ENNReal.one_ne_top
  simp only [eLpNorm_one_eq_lintegral_enorm, Real.enorm_of_nonneg (energyDensity_nonneg he _ _)]
    at h3
  refine h3.trans (mul_le_mul_right ?_ _)
  calc _ ≤ ∫⁻ x in p '' closedBall 0 s, (2 * ENNReal.ofReal (X x ^ 2 * energyDensity he A x) +
          2 * ∑ i : Fin 3, (‖cutError he X V A 0 i.succ x‖ₑ ^ 2 +
            ‖cutError he X V A (i + 1).succ (i + 2).succ x‖ₑ ^ 2)) ∂frameVolume e := by
        refine lintegral_mono fun x => ?_
        refine (ENNReal.ofReal_le_ofReal (h.energyDensity_cutTransform_le hρ x)).trans_eq ?_
        have h4 (z : ℍ[ℝ]) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        have h5 : 0 ≤ energyDensity he A x := energyDensity_nonneg he A x
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity,
          ENNReal.ofReal_ofNat]
        simp only [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h4]
    _ = 2 * ∫⁻ x in p '' closedBall 0 s, ENNReal.ofReal (X x ^ 2 * energyDensity he A x)
          ∂frameVolume e + 2 * ∑ i : Fin 3, (∫⁻ x in p '' closedBall 0 s,
            ‖cutError he X V A 0 i.succ x‖ₑ ^ 2 ∂frameVolume e + ∫⁻ x in p '' closedBall 0 s,
              ‖cutError he X V A (i + 1).succ (i + 2).succ x‖ₑ ^ 2 ∂frameVolume e) := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ fun i _ => hm' _ _ _ _]
        simp only [lintegral_add_left (hm _ _)]
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_right h2 _) ((mul_le_mul_right (Finset.sum_le_card_nsmul _ _
          (δ ^ 2 + δ ^ 2) fun i _ => add_le_add (h1 _ _) (h1 _ _)) _).trans_eq ?_)
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Powers of small radii. -/
private theorem rpow_div_eight_le {s a : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (-1 / 3 ≤ a → (s / 8) ^ a ≤ 2 * s ^ (-1 / 3 : ℝ)) ∧
      (2 / 3 ≤ a → (s / 8) ^ a ≤ s ^ (2 / 3 : ℝ)) := by
  have h8 : s / 8 ≤ 1 := by linarith
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · refine (Real.rpow_le_rpow_of_exponent_ge (by positivity) h8 ha).trans_eq ?_
    rw [Real.div_rpow hs.le (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two, show (3 : ℝ) * (-1 / 3) = -1 by norm_num, Real.rpow_neg_one]
    ring
  · exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) h8 ha).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))

omit [BoundarylessManifold I M] in
/-- **Cutting off near an orbit.** -/
theorem exists_isCut_of_shell [I.Boundaryless] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (P : Perturbation (I := I) e q) {x : M} (hx : HasOuterExtension I q x)
    {θ : ℝ} (hθ : 0 < θ) (L : ℝ) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ (p : E₄ → M) (r : M → E₄) (R C ε s₀ : ℝ), IsFrameChart he p r R θ ∧ p 0 = x ∧
      p '' ball 0 R ⊆ N ∧ 0 < ε ∧ 0 < s₀ ∧ s₀ < R ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (s E : ℝ),
        IsConnection I q A → 0 < s → s ≤ s₀ → 0 ≤ E → E ≤ ε →
        (∀ y ∈ closedBall 0 s \ closedBall 0 (s / 10000), ∀ i,
          ‖selfDualCurvature he A i (p y)‖ ≤ L) →
        ∫⁻ y in p '' (ball 0 s \ closedBall 0 (s / 10000)), ENNReal.ofReal (energyDensity he A y)
          ∂frameVolume e ≤ ENNReal.ofReal E →
        ∃ A', IsCut he P A A' (⋃ g : G, (fun y => g • y) '' (p '' closedBall 0 s))
          (ENNReal.ofReal (C * ((√E + s ^ 2) * s ^ (-1 / 3 : ℝ) + s ^ (2 / 3 : ℝ)))) := by
  obtain ⟨θ₁, ε₁, C₁, hθ₁, hε₁, hC₁, hgauge⟩ := exists_isHoleGauge he ht
  obtain ⟨C₂, hC₂, hpert⟩ := exists_eLpNorm_perturbed_cutTransform_le (I := I) (M := M) (G := G)
  obtain ⟨V, hVN, hVo, hxV, hVg⟩ := exists_disjoint_translates ht hN
  obtain ⟨p, r, R, hp, hp0, hpV⟩ := exists_isFrameChart he x (hVo.mem_nhds hxV)
    (θ := min (min θ θ₁) (1 / 8)) (by positivity)
  have hle {θ' : ℝ} (h : min (min θ θ₁) (1 / 8) ≤ θ') : IsFrameChart he p r R θ' :=
    { hp with abs_sub_le := fun y hy i j => (hp.abs_sub_le y hy i j).trans h }
  have hp₁ : IsFrameChart he p r R θ₁ := hle ((min_le_left _ _).trans (min_le_right _ _))
  have hp₂ : IsFrameChart he p r R (1 / 8) := hle (min_le_right _ _)
  have hdis (g : G) : ∀ y ∈ p '' ball 0 R, g • y ∈ p '' ball 0 R → g = 1 :=
    fun y hy hy' => hVg g y (hpV hy) (hpV hy')
  obtain ⟨ρ₀, hρ₀, hρR, hfill⟩ := hgauge hp₁ hdis (hp0 ▸ hx)
  set K : ℝ := Fintype.card G * (2 + 12 * C₁ ^ 2 * (1 + L ^ 2)) with hK
  set K' : ℝ := 12 * C₁ * (1 + |L|) with hK'
  set K'' : ℝ := C₂ * (P.majorant.bound + 3 * |L| + P.bound) with hK''
  refine ⟨p, r, R, K + K' + K'', min ε₁ 1, min (min ρ₀ 1) (ε₁ / (L ^ 2 + 1)),
    hle ((min_le_left _ _).trans (min_le_left _ _)), hp0, hpV.trans hVN, by positivity,
    by positivity, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)), ?_⟩
  intro A s E hA hs hs₀ hE hEε hL hshell
  have hs1 : s ≤ ρ₀ := hs₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s ≤ 1 := hs₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : s ≤ ε₁ / (L ^ 2 + 1) := hs₀.trans (min_le_right _ _)
  set ρ := s / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ ρ₀ := by linarith
  have hL2 : L ^ 2 * ρ ^ 4 ≤ ε₁ := by
    have h1 : ρ ^ 4 ≤ s := (pow_le_pow_left₀ hρ0.le (by linarith) 4).trans
      (pow_le_of_le_one hs.le hs2 (by norm_num))
    have h2 : (L ^ 2 + 1) * s ≤ ε₁ := by rwa [le_div_iff₀' (by positivity)] at hs3
    nlinarith [sq_nonneg L]
  have hsub : p '' {y | ρ / 300 < ‖y‖ ∧ ‖y‖ < 8 * ρ} ⊆ p '' (ball 0 s \ closedBall 0 (s / 10000)) :=
    image_mono fun y hy => ⟨mem_ball_zero_iff.2 (by linarith [hy.2]), fun h => by
      linarith [hy.1, mem_closedBall_zero_iff.1 h]⟩
  obtain ⟨X, W, h, herr⟩ := hfill hρ0 hρ1 hA hE (hEε.trans (min_le_left _ _)) hL2
    ((lintegral_mono_set hsub).trans hshell) fun y hy hy' => hL y
      ⟨mem_closedBall_zero_iff.2 (by linarith), fun h => by
        linarith [mem_closedBall_zero_iff.1 h]⟩
  have hsR : s < R := by linarith
  -- the constants
  set S : ℝ := (√E + s ^ 2) * s ^ (-1 / 3 : ℝ) with hS
  set T : ℝ := s ^ (2 / 3 : ℝ) with hT
  have hS0 : 0 ≤ S := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hK'0 : 0 ≤ K' := by positivity
  have hK''0 : 0 ≤ K'' := by positivity
  have hρ4 : ρ ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ hρ0.le (by linarith) 4
  have hE2 : √E ^ 2 = E := Real.sq_sqrt hE
  refine ⟨cutTransform e X W A, h.isConnection ht hp hρ0 hA, ?_, ⟨W, h.isTwisted, fun y hy => ?_⟩,
    ?_, fun k hk S' => ?_⟩
  · exact isClosed_iUnion_of_finite fun g => (ht.homeomorph g).isClosedMap _
      ((isCompact_closedBall _ _).image_of_continuousOn
        (hp.contMDiffOn.continuousOn.mono (closedBall_subset_ball hsR))).isClosed
  · have h1 (g : G) : g • y ∉ p '' closedBall 0 s := fun hg =>
      hy (mem_iUnion.2 ⟨g⁻¹, _, hg, inv_smul_smul g y⟩)
    obtain ⟨h2, h3⟩ := h.contMDiffAt y fun g hg =>
      h1 g (hg ▸ mem_image_of_mem p (mem_closedBall_self hs.le))
    refine ⟨h2, h3, fun i => ?_⟩
    rw [cutTransform, h.eq_one y fun g hg => h1 g (image_mono (fun z hz =>
      mem_closedBall_zero_iff.2 (by linarith [mem_ball_zero_iff.1 hz])) hg), one_smul]
  · have h1 (i j : Fin 4) : eLpNorm (cutError he X W A i j) 2 (frameVolume e) ≤
        ENNReal.ofReal (C₁ * √(E + L ^ 2 * ρ ^ 4)) := by
      refine (herr 2 one_le_two ?_ i j).trans_eq ?_
      · rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
        norm_num
      · norm_num
    refine (h.lintegral_energyDensity_le ht hp hρ0 hsR hA h1).trans ?_
    have h2 : p '' (ball 0 s \ closedBall 0 (ρ / 2)) ⊆ p '' (ball 0 s \ closedBall 0 (s / 10000)) :=
      image_mono (sdiff_subset_sdiff_right (closedBall_subset_closedBall (by linarith)))
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right ((lintegral_mono_set h2).trans hshell) _)
      le_rfl) _).trans ?_
    have h3 : 0 ≤ E + L ^ 2 * ρ ^ 4 := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_ofNat 12, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt h3]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : E ≤ √E := by
      have h5 : √E ≤ 1 := Real.sqrt_le_one.2 (hEε.trans (min_le_right _ _))
      nlinarith [Real.sqrt_nonneg E]
    have h5 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one hs.le hs2 (by norm_num)
    have h6 : √E + s ^ 2 ≤ S := le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs2 (by norm_num))
    have h7 : 2 * E + 12 * (C₁ ^ 2 * (E + L ^ 2 * ρ ^ 4)) ≤
        (2 + 12 * C₁ ^ 2 * (1 + L ^ 2)) * (√E + s ^ 2) := by
      have h8 : E + L ^ 2 * ρ ^ 4 ≤ (1 + L ^ 2) * (√E + s ^ 2) := by
        have h9 : L ^ 2 * ρ ^ 4 ≤ L ^ 2 * s ^ 2 := by
          gcongr
          exact hρ4.trans h5
        linarith [mul_nonneg (sq_nonneg L) (Real.sqrt_nonneg E), sq_nonneg s]
      linarith [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 12 * C₁ ^ 2), sq_nonneg s]
    calc _ ≤ Fintype.card G * ((2 + 12 * C₁ ^ 2 * (1 + L ^ 2)) * (√E + s ^ 2)) := by gcongr
      _ = K * (√E + s ^ 2) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  · have h1 : 1 ≤ k ∧ k ≤ 5 / 2 ∧ k ≠ ⊤ ∧ -1 / 3 ≤ 4 / k.toReal - 2 ∧ 2 / 3 ≤ 4 / k.toReal - 1 := by
      rcases hk with rfl | rfl
      · refine ⟨one_le_two, ?_, by simp, by norm_num, by norm_num⟩
        rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
        norm_num
      · refine ⟨(ENNReal.toReal_le_toReal (by simp) (by finiteness)).1 ?_,
          (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_, by finiteness, ?_,
          ?_⟩ <;> norm_num [ENNReal.toReal_div]
    refine (hpert (σ := s) (L := |L|) hp₂ le_rfl ht hdis hρ0 (by linarith) (by linarith) h hA
      (abs_nonneg L) (fun y hy hy' i => (hL y ⟨mem_closedBall_zero_iff.2 hy', fun h => by
        linarith [mem_closedBall_zero_iff.1 h]⟩ i).trans (le_abs_self L)) h1.1 h1.2.2.1
          (herr k h1.1 h1.2.1) P S').trans ?_
    refine add_le_add_right ?_ _
    rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : √(E + L ^ 2 * ρ ^ 4) ≤ (1 + |L|) * (√E + s ^ 2) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc E + L ^ 2 * ρ ^ 4 ≤ √E ^ 2 + |L| ^ 2 * s ^ 4 := by rw [hE2, sq_abs]; gcongr
        _ ≤ (√E + |L| * s ^ 2) ^ 2 := by
          linarith [(by positivity : 0 ≤ 2 * √E * (|L| * s ^ 2)),
            (by ring : (√E + |L| * s ^ 2) ^ 2 = √E ^ 2 + |L| ^ 2 * s ^ 4 + 2 * √E * (|L| * s ^ 2))]
        _ ≤ _ := by
          gcongr
          linarith [mul_nonneg (abs_nonneg L) (Real.sqrt_nonneg E), sq_nonneg s]
    have h3 := (rpow_div_eight_le hs hs2).1 h1.2.2.2.1
    have h4 := (rpow_div_eight_le hs hs2).2 h1.2.2.2.2
    have h5 : s ^ (4 / k.toReal) ≤ T :=
      Real.rpow_le_rpow_of_exponent_ge hs hs2 (by linarith [h1.2.2.2.2])
    calc _ ≤ 6 * (C₁ * ((1 + |L|) * (√E + s ^ 2)) * (2 * s ^ (-1 / 3 : ℝ))) +
          C₂ * (P.majorant.bound * T + (3 * |L| + P.bound) * T) := by gcongr
      _ = K' * S + K'' * T := by
          rw [hK', hK'', hS]
          ring
      _ ≤ _ := by
          rw [mul_add]
          gcongr <;> linarith

end FurtherProofs.PropertyP
