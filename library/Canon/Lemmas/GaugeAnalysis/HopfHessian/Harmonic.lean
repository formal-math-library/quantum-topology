/-
Bounded harmonic sections on the complement of the Hopf link with its arc are parallel.
-/
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Cutoff

/-!
# Bounded harmonic sections are parallel

The link and the arc are negligible for the Dirichlet energy of the cone metric, so a bounded
imaginary section `ξ` with `d_B * d_B ξ = 0` on the complement has finite energy, and it is zero.

## Main results

* `GaugeAnalysis.HopfHessian.covDeriv_eq_zero_of_harmonic`: bounded harmonic sections are parallel.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric MeasureTheory SingularInstanton GaugeAnalysis.InstantonChain Filter

noncomputable section

namespace GaugeAnalysis.HopfHessian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function smooth on the complement that vanishes outside the support of a cut-off is smooth
on the sphere. -/
theorem smoothOn_sphere_of_support {n : ℕ} {f : ℍ[ℝ] → F} (hf : SmoothOn f greatHopf.complement)
    (h0 : ∀ x, ‖x‖ = 1 → x ∉ cutoffSupport n → f x = 0) : SmoothOn f (sphere 0 1) := by
  classical
  have he : ∀ x : ℍ[ℝ], ‖x‖ = 1 → (cutoffSupport n).indicator f x = f x := fun x hx => by
    by_cases hmem : x ∈ cutoffSupport n
    · exact Set.indicator_of_mem hmem f
    · rw [Set.indicator_of_notMem hmem, h0 x hx hmem]
  have hs : SmoothOn ((cutoffSupport n).indicator f) greatHopf.complement :=
    ContDiffOn.congr hf fun x hx => he _ (mem_complement_greatHopf_iff.1 hx).1
  exact ContDiffOn.congr (SmoothOn.of_support_subset isOpen_hopfCone complement_greatHopf_eq hs
    (isClosed_cutoffSupport n) (cutoffSupport_subset n) fun x hx => Set.indicator_of_notMem hx f)
    fun x hx => (he _ (mem_sphere_zero_iff_norm.1 hx)).symm

/-- A function continuous on the complement that vanishes outside the support of a cut-off is
continuous on the sphere. -/
theorem continuousOn_sphere_of_support {n : ℕ} {f : ℍ[ℝ] → ℝ}
    (hf : ContinuousOn f greatHopf.complement)
    (h0 : ∀ x, ‖x‖ = 1 → x ∉ cutoffSupport n → f x = 0) : ContinuousOn f (sphere 0 1) := by
  intro x hx
  by_cases hmem : x ∈ cutoffSupport n
  · have hV : x ∈ greatHopf.complement := cutoffSupport_subset n hmem
    rw [complement_greatHopf_eq] at hf hV
    exact (continuousWithinAt_inter (isOpen_hopfCone.mem_nhds hV.1)).1
      (by rw [Set.inter_comm]; exact hf x hV)
  · refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      (h0 x (mem_sphere_zero_iff_norm.1 hx) hmem)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isClosed_cutoffSupport n).isOpen_compl.mem_nhds hmem)]
      with y hy hy' using h0 y (mem_sphere_zero_iff_norm.1 hy) hy'

/-- The coefficient of the energy as a pairing of forms. -/
theorem energy_eq_sum_inner (c : Fin 3 → ℍ[ℝ] → ℝ) (x : ℍ[ℝ]) :
    energy (fun a => c a x) x =
      ∑ a, ⟪starOne (coneMetric hopfFn) (fun d y => c d y • (1 : ℍ[ℝ])) a x,
        c a x • (1 : ℍ[ℝ])⟫ := by
  rw [sum_inner_starOne (coneMetric hopfFn) (fun d y => c d y • (1 : ℍ[ℝ])) x, energy]
  simp [dotProduct, Matrix.mulVec]

/-- The expansion of the square of `* (χ ν + 2 t ξ)`. -/
theorem sum_inner_starOne_add (ν : Fin 3 → ℍ[ℝ]) (t : Fin 3 → ℝ) (χ : ℝ) (q x : ℍ[ℝ]) :
    ∑ a, ⟪starOne (coneMetric hopfFn) (fun d _ => χ • ν d + (2 * t d) • q) a x,
        χ • ν a + (2 * t a) • q⟫ =
      χ ^ 2 * (∑ a, ⟪starOne (coneMetric hopfFn) (fun d _ => ν d) a x, ν a⟫) +
        4 * χ * (∑ a, t a * ⟪q, starOne (coneMetric hopfFn) (fun d _ => ν d) a x⟫) +
        4 * ⟪q, q⟫ * energy t x := by
  have hs : ∀ i j, (coneMetric hopfFn x)⁻¹ i j = (coneMetric hopfFn x)⁻¹ j i := fun i j => by
    simpa using ((posDef_coneMetric hopfFn x).inv.isHermitian.apply i j).symm
  simp only [starOne, energy, dotProduct, Matrix.mulVec, Fin.sum_univ_three, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, hs 1 0, hs 2 0,
    hs 2 1, inner_eq_components]
  ring

/-- **Bounded harmonic sections are parallel.** -/
theorem covDeriv_eq_zero_of_harmonic {B : Form} (hB : ∀ a, SmoothOn (B a) greatHopf.complement)
    (hBre : ∀ a, ∀ x ∈ greatHopf.complement, (B a x).re = 0) {ξ : ℍ[ℝ] → ℍ[ℝ]}
    (hξ : SmoothOn ξ greatHopf.complement) {C : ℝ} (hbd : ∀ x ∈ greatHopf.complement, ‖ξ x‖ ≤ C)
    (h : ∀ x ∈ greatHopf.complement, covDiv B (starOne (coneMetric hopfFn) (covDeriv B ξ)) x = 0)
    (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) : covDeriv B ξ a x = 0 := by
  set V := greatHopf.complement
  set G := coneMetric hopfFn
  have hU := isOpen_hopfCone
  have hV := complement_greatHopf_eq
  have hVs : V ⊆ sphere 0 1 := fun y hy =>
    mem_sphere_zero_iff_norm.2 (mem_complement_greatHopf_iff.1 hy).1
  set ν : Form := covDeriv B ξ
  set T : Form := starOne G ν
  have hν : ∀ b, SmoothOn (ν b) V := fun b => smoothOn_covDeriv hU hV hB hξ b
  have hT : ∀ b, SmoothOn (T b) V := fun b =>
    smoothOn_starOne smoothOn_hopfMetric (fun y _ => (posDef_coneMetric hopfFn y).det_pos) hν b
  set Q : ℍ[ℝ] → ℝ := fun y => ∑ b, ⟪T b y, ν b y⟫
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => sum_inner_starOne_nonneg (posDef_coneMetric hopfFn y) ν
  have hQc : ContinuousOn Q V :=
    continuousOn_finsetSum _ fun b _ => ((hT b).continuousOn hVs).inner ((hν b).continuousOn hVs)
  set d : ℕ → Fin 3 → ℍ[ℝ] → ℝ := fun n b => frameDeriv b (cutoff n)
  set E : ℕ → ℍ[ℝ] → ℝ := fun n y => energy (fun b => d n b y) y
  set P : ℕ → ℍ[ℝ] → ℝ := fun n y => cutoff n y ^ 2 * Q y
  have hcut : ∀ n, SmoothOn (cutoff n) (sphere 0 1) := fun n =>
    SmoothOn.of_contDiff (contDiff_cutoff n) subset_rfl
  have hPc : ∀ n, ContinuousOn (P n) (sphere 0 1) := fun n =>
    continuousOn_sphere_of_support (n := n)
      ((((contDiff_cutoff n).continuous.pow 2).continuousOn).mul hQc)
      fun y hy hmem => by simp [P, cutoff_eq_zero hy hmem]
  have hEc : ∀ n, ContinuousOn (E n) (sphere 0 1) := fun n => by
    refine continuousOn_sphere_of_support (n := n) ?_ fun y hy hmem => by
      simp [E, d, frameDeriv_cutoff_eq_zero _ hy hmem, energy, dotProduct]
    have hd : ∀ b, SmoothOn (fun y => d n b y • (1 : ℍ[ℝ])) V := fun b =>
      ContDiffOn.smul (smoothOn_frameDeriv hU hV ((hcut n).mono_sphere hVs) b) contDiffOn_const
    refine ContinuousOn.congr ?_ fun y _ => energy_eq_sum_inner (d n) y
    exact continuousOn_finsetSum _ fun b _ => ((smoothOn_starOne smoothOn_hopfMetric
      (fun y _ => (posDef_coneMetric hopfFn y).det_pos) hd b).continuousOn hVs).inner
        ((hd b).continuousOn hVs)
  -- the inequality of one cut-off
  have hone : ∀ n, sphereIntegral (P n) ≤ 4 * C ^ 2 * sphereIntegral (E n) := by
    intro n
    set g : Fin 3 → ℍ[ℝ] → ℝ := fun b y => cutoff n y * cutoff n y * ⟪ξ y, T b y⟫
    have hgs : ∀ b, SmoothOn (g b) (sphere 0 1) := fun b =>
      smoothOn_sphere_of_support (n := n)
        (ContDiffOn.mul (ContDiffOn.mul ((hcut n).mono_sphere hVs) ((hcut n).mono_sphere hVs))
          (hξ.inner ℝ (hT b)))
        fun y hy hmem => by simp [g, cutoff_eq_zero hy hmem]
    have hdiv : ∀ y ∈ V, ∑ b, frameDeriv b (g b) y =
        2 * cutoff n y * (∑ b, d n b y * ⟪ξ y, T b y⟫) + P n y := by
      intro y hy
      have hc := (hcut n).mono_sphere hVs
      have e : ∀ b, frameDeriv b (g b) y = 2 * cutoff n y * (d n b y * ⟪ξ y, T b y⟫) +
          cutoff n y ^ 2 * (⟪T b y, ν b y⟫ + ⟪ξ y, covDeriv B (T b) b y⟫) := fun b => by
        rw [show g b = fun z => (fun z => cutoff n z * cutoff n z) z * (fun z => ⟪ξ z, T b z⟫) z
            from rfl,
          frameDeriv_mul_real hU hV (f := fun z => cutoff n z * cutoff n z)
            (h := fun z => ⟪ξ z, T b z⟫) (ContDiffOn.mul hc hc) (hξ.inner ℝ (hT b)) b hy,
          frameDeriv_mul_real hU hV hc hc b hy,
          frameDeriv_inner_covDeriv hU hV hBre hξ (hT b) b hy,
          real_inner_comm (covDeriv B ξ b y) (T b y)]
        simp only [d]
        ring
      have hdiv0 : ∑ b, ⟪ξ y, covDeriv B (T b) b y⟫ = 0 := by
        rw [← inner_sum, ← covDiv_eq, h y hy, inner_zero_right]
      rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_add_distrib, hdiv0, add_zero]
    have hpt : ∀ y, ‖y‖ = 1 → P n y ≤ 2 * (∑ b, frameDeriv b (g b) y) + 4 * C ^ 2 * E n y := by
      intro y hy
      by_cases hmem : y ∈ cutoffSupport n
      · have hyV := cutoffSupport_subset n hmem
        have h0 := sum_inner_starOne_nonneg (posDef_coneMetric hopfFn y)
          (fun b _ => cutoff n y • ν b y + (2 * d n b y) • ξ y)
        rw [sum_inner_starOne_add (fun b => ν b y) (fun b => d n b y)] at h0
        have hq : ⟪ξ y, ξ y⟫ ≤ C ^ 2 := by
          rw [real_inner_self_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd y hyV) 2
        have hE : ⟪ξ y, ξ y⟫ * E n y ≤ C ^ 2 * E n y :=
          mul_le_mul_of_nonneg_right hq (energy_nonneg _ _)
        rw [hdiv y hyV]
        change 0 ≤ cutoff n y ^ 2 * Q y + 4 * cutoff n y * (∑ b, d n b y * ⟪ξ y, T b y⟫) +
          4 * ⟪ξ y, ξ y⟫ * E n y at h0
        simp only [P] at *
        linarith
      · have hz : ∀ b, frameDeriv b (g b) y = 0 := fun b => by
          have hc : Tendsto (fun s : ℝ =>
              y * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit b)) (𝓝 0) (𝓝 y) := by
            have h1 := (hasDerivAt_frameCurve y (imUnit b)).continuousAt
            rwa [ContinuousAt, frameCurve_zero] at h1
          refine (EventuallyEq.deriv_eq ?_).trans (deriv_const 0 (0 : ℝ))
          filter_upwards [hc.eventually ((isClosed_cutoffSupport n).isOpen_compl.mem_nhds hmem)]
            with s hs
          simp [g, cutoff_eq_zero ((norm_frameCurve b y s).trans hy) hs]
        simp only [P, cutoff_eq_zero hy hmem, hz, Finset.sum_const_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero, zero_add]
        exact mul_nonneg (by positivity) (energy_nonneg _ _)
    have hi := fun b => integrable_comp_toQuaternion (continuousOn_frameDeriv (hgs b) b)
    have hint : (∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ∑ b, frameDeriv b (g b) (toQuaternion p)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) = 0 := by
      rw [integral_finsetSum _ fun b _ => hi b]
      exact Finset.sum_eq_zero fun b _ => sphereIntegral_frameDeriv (hgs b) b
    have hsum := (integrable_finsetSum Finset.univ fun b _ => hi b).const_mul 2
    have hEi := (integrable_comp_toQuaternion (hEc n)).const_mul (4 * C ^ 2)
    refine (integral_mono (integrable_comp_toQuaternion (hPc n)) (hsum.add hEi) fun p =>
      hpt _ (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p))).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add hsum hEi, integral_const_mul, integral_const_mul, hint, mul_zero, zero_add]
    rfl
  -- the limit
  have hzero : ∀ m, ∀ y, ‖y‖ = 1 → P m y = 0 := by
    obtain ⟨K, hK⟩ := sphereIntegral_energy_cutoff_le
    intro m y hy
    have hPnn : ∀ n z, 0 ≤ P n z := fun n z => mul_nonneg (sq_nonneg _) (hQ0 z)
    refine eq_zero_of_sphere_integral_eq_zero (hPc m) (fun z _ => hPnn m z)
      (le_antisymm ?_ (integral_nonneg fun p => hPnn m _)) hy
    have hlim : Tendsto (fun n : ℕ => 4 * C ^ 2 * (K / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => K / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
      simpa using h1.const_mul (4 * C ^ 2)
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_cutoff_eq_one m] with n hn
    refine le_trans ?_ ((hone n).trans (mul_le_mul_of_nonneg_left (hK n) (by positivity)))
    refine integral_mono (integrable_comp_toQuaternion (hPc m))
      (integrable_comp_toQuaternion (hPc n)) fun p => ?_
    by_cases hmem : toQuaternion p ∈ cutoffSupport m
    · simp only [P, hn _ hmem, one_pow, one_mul]
      refine mul_le_of_le_one_left (hQ0 _) ?_
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_cutoff_le m _)
    · simp only [P, cutoff_eq_zero (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)) hmem,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact hPnn n _
  have hpos : ∀ y, ‖y‖ = 1 → 0 < linkSq y → 0 < planeSq y → ν a y = 0 := fun y hy hs hp => by
    obtain ⟨m, hm⟩ := (eventually_cutoff_eq_one_of_pos hs hp).exists
    have h0 := hzero m y hy
    simp only [P, hm y le_rfl le_rfl, one_pow, one_mul] at h0
    exact eq_zero_of_sum_inner_starOne_eq_zero (posDef_coneMetric hopfFn y) h0 a
  -- density
  have hx1 := (mem_complement_greatHopf_iff.1 hx).1
  have hs : 0 < linkSq x := real_inner_self_pos.2 (hopfFn_ne_zero hx)
  rcases (show 0 ≤ planeSq x by unfold planeSq; positivity).lt_or_eq with hp | hp
  · exact hpos x hx1 hs hp
  set c : ℝ → ℍ[ℝ] := fun s => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit 0)
  have hc : Tendsto c (𝓝[>] 0) (𝓝 x) := by
    have h1 := (hasDerivAt_frameCurve x (imUnit 0)).continuousAt
    rw [ContinuousAt, frameCurve_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hcV : ∀ᶠ s in 𝓝[>] 0, c s ∈ V := by
    filter_upwards [hc.eventually (hU.mem_nhds (hV ▸ hx : x ∈ _ ∩ sphere (0 : ℍ[ℝ]) 1).1)] with s hs
    exact mem_complement_greatHopf_iff.2 ⟨(norm_frameCurve 0 x s).trans hx1, hs⟩
  have hlim : Tendsto (fun s => ν a (c s)) (𝓝[>] 0) (𝓝 (ν a x)) :=
    (((hν a).continuousOn hVs) x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hc, hcV⟩)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  have hlc : Continuous linkSq := Continuous.inner
    (contDiff_hopfFn.continuous (𝕜 := ℝ) (n := ∞)) (contDiff_hopfFn.continuous (𝕜 := ℝ) (n := ∞))
  have hls : ∀ᶠ s in 𝓝[>] 0, 0 < linkSq (c s) :=
    hc.eventually ((isOpen_lt continuous_const hlc).mem_nhds hs)
  filter_upwards [hls, Ioo_mem_nhdsGT Real.pi_pos] with s hs' hsπ
  refine (hpos _ ((norm_frameCurve 0 x s).trans hx1) hs' ?_).symm
  simp only [planeSq, inner_eq_components, re_imUnit, imUnit_coords] at hp ⊢
  simp only [zero_mul, one_mul, zero_add, add_zero] at hp ⊢
  have hI : x.imI = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imK]
  have hK : x.imK = 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imK]
  have hn : x.re ^ 2 + x.imJ ^ 2 = 1 := by
    have h1 : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx1, one_mul]
    simpa [hI, hK] using h1
  have e1 : (c s).imI = Real.sin s * x.re := by
    simp [c, Quaternion.imI_mul, re_imUnit, imUnit_coords, hI, hK]
    ring
  have e2 : (c s).imK = -(Real.sin s * x.imJ) := by
    simp [c, Quaternion.imK_mul, re_imUnit, imUnit_coords, hI, hK]
    ring
  have hsin := Real.sin_pos_of_pos_of_lt_pi hsπ.1 hsπ.2
  rw [e1, e2, show (Real.sin s * x.re) ^ 2 + (-(Real.sin s * x.imJ)) ^ 2 =
    Real.sin s ^ 2 * (x.re ^ 2 + x.imJ ^ 2) by ring, hn, mul_one]
  positivity

end GaugeAnalysis.HopfHessian
