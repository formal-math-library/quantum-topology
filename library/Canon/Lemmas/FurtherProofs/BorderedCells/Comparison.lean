/-
Two solutions on the disc that are near each other at the circle.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.CutOff
import Canon.Lemmas.FurtherProofs.BorderedCells.LogEnergy
import Canon.Lemmas.FurtherProofs.BorderedCells.Radii

/-!
# Comparison on the disc

A weight for structures of the unit disc is a positive function with a superharmonic square for all
of them that tends to zero at some points of the circle and stays away from it at the others.  With
one, two maps to the strip whose real parts have the same limits at the other points of the circle
have real parts that differ by at most a multiple of the distance of their structures.

## Main definitions

* `FurtherProofs.BorderedCells.IsWeight`: the weights.

## Main results

* `FurtherProofs.BorderedCells.IsWeight.exists_le_mul`: the comparison.
-/

open Set MeasureTheory Filter Metric
open FloerTheory.BorderedNice (circleMap_mem_ball_one)
open scoped Topology Real Interval

noncomputable section

namespace FurtherProofs.BorderedCells

/-- A weight for the structures `κ` of the unit disc that tends to zero exactly at the points of `S`
on the circle. -/
structure IsWeight (κ : ℝ → ℂ → ℂ →L[ℝ] ℂ) (S : Set ℂ) (w : ℂ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiffOn : ContDiffOn ℝ 2 w (ball 0 1)
  /-- Its values are positive and at most one. -/
  mem_Ioc : ∀ z ∈ ball (0 : ℂ) 1, w z ∈ Ioc (0 : ℝ) 1
  /-- The differential of its square composed with the structures is smooth. -/
  contDiffOn_comp : ContDiffOn ℝ 1
    (fun q : ℝ × ℂ => (fderiv ℝ (fun y => w y ^ 2) q.2).comp (κ q.1 q.2))
      (Ioo (0 : ℝ) 1 ×ˢ ball 0 1)
  /-- The square is superharmonic. -/
  curl_nonneg : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1,
    0 ≤ fderiv ℝ (fun y => (fderiv ℝ (fun y => w y ^ 2) y).comp (κ r y)) z 1 Complex.I -
      fderiv ℝ (fun y => (fderiv ℝ (fun y => w y ^ 2) y).comp (κ r y)) z Complex.I 1
  /-- The limits in the set. -/
  tendsto_zero : ∀ c ∈ S, Tendsto w (𝓝[ball 0 1] c) (𝓝 0)
  /-- The other points of the circle. -/
  exists_le : ∀ c : ℂ, ‖c‖ = 1 → c ∉ S → ∃ m > 0, ∀ᶠ z in 𝓝[ball 0 1] c, m ≤ w z
  /-- The energy is finite. -/
  integrableOn : IntegrableOn (fun z => ‖fderiv ℝ w z‖ ^ 2 / w z) (ball 0 1)

/-- A property that holds in the disc near every point of the circle holds outside a smaller
disc. -/
theorem exists_radius_of_eventually {p : ℂ → Prop}
    (h : ∀ c : ℂ, ‖c‖ = 1 → ∀ᶠ z in 𝓝[ball 0 1] c, p z) :
    ∃ R ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, R < ‖z‖ → p z := by
  have hU : {z : ℂ | z ∈ ball (0 : ℂ) 1 → p z} ∈ 𝓝ˢ (sphere (0 : ℂ) 1) :=
    mem_nhdsSet_iff_forall.2 fun c hc => eventually_nhdsWithin_iff.1 (h c (by simpa using hc))
  obtain ⟨ε, hε, hsub⟩ := (hasBasis_nhdsSet_thickening (isCompact_sphere (0 : ℂ) 1)).mem_iff.1 hU
  refine ⟨max (1 / 2) (1 - ε), ⟨by positivity, max_lt one_half_lt_one (by linarith)⟩,
    fun z hz hR => hsub ?_ hz⟩
  have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by norm_num) ((le_max_left _ _).trans_lt hR)
  refine mem_thickening_iff.2 ⟨(‖z‖ : ℂ)⁻¹ * z, ?_, ?_⟩
  · simp [hz0.ne']
  · have e : z - (‖z‖ : ℂ)⁻¹ * z = ((‖z‖ - 1 : ℝ) : ℂ) * ((‖z‖ : ℂ)⁻¹ * z) := by
      have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
      push_cast
      field_simp
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(‖z‖ : ℂ)⁻¹ * z‖ = 1 := by simp [hz0.ne']
    have h2 := (le_max_right (1 / 2) (1 - ε)).trans_lt hR
    rw [h1, mul_one, abs_of_neg (by linarith [mem_ball_zero_iff.1 hz])]
    linarith

namespace IsWeight

variable {κ : ℝ → ℂ → ℂ →L[ℝ] ℂ} {S : Set ℂ} {w p₀ q₀ : ℂ → ℝ} {M L a b r : ℝ}

/-- On a sector over an arc that misses the set the weight is bounded below. -/
theorem exists_le_sector (hw : IsWeight κ S w) (harc : ∀ t ∈ Icc a b, circleMap 0 1 t ∉ S) :
    ∃ m > 0, ∀ ρ ∈ Ico r 1, 0 ≤ ρ → ∀ t ∈ Icc a b, m ≤ w (circleMap 0 ρ t) := by
  set A : Set ℂ := (fun q : ℝ × ℝ => circleMap 0 q.1 q.2) '' Icc 0 1 ×ˢ Icc a b
  have hA : IsCompact A := (isCompact_Icc.prod isCompact_Icc).image (by unfold circleMap; fun_prop)
  obtain ⟨m, hm, h⟩ : ∃ m > 0, ∀ z ∈ A, z ∈ ball (0 : ℂ) 1 → m ≤ w z := by
    refine hA.induction_on (p := fun s => ∃ m > 0, ∀ z ∈ s, z ∈ ball (0 : ℂ) 1 → m ≤ w z)
      ⟨1, one_pos, by simp⟩ (fun s t hst ⟨m, hm, h⟩ => ⟨m, hm, fun z hz => h z (hst hz)⟩)
      (fun s t ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => ⟨min m m', lt_min hm hm', fun z hz hzb => ?_⟩) ?_
    · rcases hz with hz | hz
      exacts [(min_le_left _ _).trans (h z hz hzb), (min_le_right _ _).trans (h' z hz hzb)]
    · rintro _ ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩
      have key : ∀ c : ℂ, (∃ m > 0, ∀ᶠ z in 𝓝[ball 0 1] c, m ≤ w z) →
          ∃ s ∈ 𝓝[A] c, ∃ m > 0, ∀ z ∈ s, z ∈ ball (0 : ℂ) 1 → m ≤ w z := fun c ⟨m, hm, h⟩ =>
        ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 h), m, hm, fun z hz => hz⟩
      refine key _ ?_
      rcases hρ.2.lt_or_eq with hρ1 | hρ1
      · have hz : circleMap (0 : ℂ) ρ t ∈ ball (0 : ℂ) 1 :=
          circleMap_mem_ball_one (by rwa [abs_of_nonneg hρ.1]) t
        have h0 := (hw.mem_Ioc _ hz).1
        refine ⟨w (circleMap 0 ρ t) / 2, half_pos h0, ?_⟩
        exact ((hw.contDiffOn.continuousOn _ hz).eventually (lt_mem_nhds (half_lt_self h0))).mono
          fun z hz => hz.le
      · simp only at hρ1
        subst hρ1
        exact hw.exists_le _ (by simp) (harc t ht)
  refine ⟨m, hm, fun ρ hρ h0 t ht => h _ ⟨(ρ, t), ⟨⟨h0, hρ.2.le⟩, ht⟩, rfl⟩ ?_⟩
  exact circleMap_mem_ball_one (by rw [abs_of_nonneg h0]; exact hρ.2) t

/-- **Comparison.**  A map whose real part has the same limits at the circle as that of the given
one, and whose structures are within `δ` of those of the given one, has on an arc of an inner circle
nowhere near a real part further away than a multiple of `δ`. -/
theorem exists_le_mul (hw : IsWeight κ S w)
    (he : IntegrableOn (fun z => w z * ‖fderiv ℝ p₀ z‖ ^ 2) (ball 0 1)) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (ha : -π ≤ a) (hab : a < b) (hb : b ≤ π) (hr : 0 < r) (hr1 : r < 1)
    (harc : ∀ t ∈ Icc a b, circleMap 0 1 t ∉ S) :
    ∃ B : ℝ, ∀ (T : ℂ → ℂ →L[ℝ] ℂ) (p₁ q₁ : ℂ → ℝ) (ε δ σ η : ℝ),
      IsCompared (ball 0 1) κ T p₀ q₀ p₁ q₁ M L ε →
      (∀ c : ℂ, ‖c‖ = 1 → c ∉ S → Tendsto (fun z => p₁ z - p₀ z) (𝓝[ball 0 1] c) (𝓝 0)) →
      0 ≤ ε → 0 < δ → ε ≤ δ → σ = 1 ∨ σ = -1 →
      (∀ t ∈ Icc a b, η ≤ σ * (p₁ (circleMap 0 r t) - p₀ (circleMap 0 r t))) → η ≤ B * δ := by
  obtain ⟨m, hm, hmw⟩ := hw.exists_le_sector (r := r) harc
  set e := fun z => w z * ‖fderiv ℝ p₀ z‖ ^ 2 + ‖fderiv ℝ w z‖ ^ 2 / w z
  have hei : IntegrableOn e (ball 0 1) := he.add hw.integrableOn
  set A := 4000 * M ^ 4 * (L + 1) ^ 2 * ∫ z in ball (0 : ℂ) 1, e z
  set D := ((volume (ball (0 : ℂ) 1)).toReal + A / m) / r
  refine ⟨2 / m * Real.exp (D / (b - a) + 1), fun T p₁ q₁ ε δ σ η h hlim hε hδ hεδ hσ hη => ?_⟩
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hB := isOpen_ball (x := (0 : ℂ)) (ε := 1)
  set P := fun z => σ * (p₁ z - p₀ z) with hPdef
  have hP1 : ∀ z ∈ ball (0 : ℂ) 1, |P z| ≤ 1 := fun z hz => by
    obtain ⟨h0, h1⟩ := h.mem_Ioo z hz
    rw [hPdef]
    simp only [abs_mul, hσa, one_mul]
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  -- near the circle the weighted difference is small
  obtain ⟨R, ⟨hR0, hR1⟩, hR⟩ := exists_radius_of_eventually (p := fun z => P z * w z ≤ δ)
    fun c hc => by
      suffices hs : Tendsto (fun z => |P z| * w z) (𝓝[ball 0 1] c) (𝓝 0) by
        filter_upwards [hs.eventually (ge_mem_nhds hδ), self_mem_nhdsWithin] with z h1 hz
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hw.mem_Ioc z hz).1.le).trans h1
      by_cases hcS : c ∈ S
      · refine squeeze_zero' ?_ ?_ (hw.tendsto_zero c hcS)
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact mul_nonneg (abs_nonneg _) (hw.mem_Ioc z hz).1.le
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact mul_le_of_le_one_left (hw.mem_Ioc z hz).1.le (hP1 z hz)
      · have hl := ((hlim c hc hcS).const_mul σ).abs
        rw [mul_zero, abs_zero] at hl
        refine squeeze_zero' ?_ ?_ hl
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact mul_nonneg (abs_nonneg _) (hw.mem_Ioc z hz).1.le
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact mul_le_of_le_one_right (abs_nonneg _) (hw.mem_Ioc z hz).2
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall _ _
  have hKB : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
  have hout : ∀ z ∈ ball (0 : ℂ) 1, z ∉ closedBall (0 : ℂ) R → σ * (p₁ z - p₀ z) * w z ≤ δ :=
    fun z hz hzK => hR z hz (by simpa using hzK)
  have hE := h.setIntegral_cutOffDeriv_le hM hL hε hσ hw.contDiffOn hw.mem_Ioc hw.contDiffOn_comp
    hw.curl_nonneg hδ hεδ hK hKB hout hei
  have hPc : ContDiffOn ℝ 1 P (ball 0 1) :=
    contDiffOn_const.mul ((h.contDiffOn₁.1.sub h.contDiffOn₀.1).of_le h12)
  have hdp : ContinuousOn (fun z => fderiv ℝ p₁ z - fderiv ℝ p₀ z) (ball 0 1) :=
    (h.contDiffOn₁.1.continuousOn_fderiv_of_isOpen hB h12).sub
      (h.contDiffOn₀.1.continuousOn_fderiv_of_isOpen hB h12)
  set N := fun z => cutOffDeriv δ (σ * (p₁ z - p₀ z) * w z) *
    (w z ^ 3 * ‖fderiv ℝ p₁ z - fderiv ℝ p₀ z‖ ^ 2)
  have hN0 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ N z := fun z hz =>
    mul_nonneg (cutOffDeriv_nonneg hδ _)
      (mul_nonneg (pow_nonneg (hw.mem_Ioc z hz).1.le 3) (sq_nonneg _))
  have hNc : ContinuousOn N (ball 0 1) :=
    ((continuous_cutOffDeriv hδ).comp_continuousOn (hPc.continuousOn.mul
      hw.contDiffOn.continuousOn)).mul ((hw.contDiffOn.continuousOn.pow 3).mul (hdp.norm.pow 2))
  have hNi : IntegrableOn N (ball 0 1) := integrableOn_of_eq_zero hB hK hKB hNc fun z hz hzK => by
    simp only [N, cutOffDeriv_eq_zero hδ (hout z hz hzK), zero_mul]
  set g := fun z => Real.sqrt (N z / (δ * m))
  have hδm : 0 < δ * m := mul_pos hδ hm
  have hgle : ∀ z ∈ ball (0 : ℂ) 1, g z ≤ 1 + N z / (δ * m) := fun z hz => by
    have h0 : 0 ≤ N z / (δ * m) := div_nonneg (hN0 z hz) hδm.le
    refine Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h1N : IntegrableOn (fun z => 1 + N z / (δ * m)) (ball (0 : ℂ) 1) :=
    (integrableOn_const measure_ball_lt_top.ne).add (hNi.div_const _)
  have hgc : ContinuousOn g (ball 0 1) := (hNc.div_const _).sqrt
  have hgi : IntegrableOn g (ball 0 1) := h1N.mono' (hgc.aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hgle z hz)
  have hgI : ∫ z in ball (0 : ℂ) 1, g z ≤ (volume (ball (0 : ℂ) 1)).toReal + A / m := by
    refine (setIntegral_mono_on hgi h1N measurableSet_ball hgle).trans ?_
    rw [integral_add (f := fun _ => (1 : ℝ)) (integrableOn_const measure_ball_lt_top.ne)
      (hNi.div_const _),
      integral_div]
    refine add_le_add (le_of_eq (by simp [Measure.real])) ?_
    rw [div_le_div_iff₀ hδm hm]
    calc (∫ z in ball (0 : ℂ) 1, N z) * m ≤ (4000 * M ^ 4 * (L + 1) ^ 2 * δ *
          ∫ z in ball (0 : ℂ) 1, e z) * m := mul_le_mul_of_nonneg_right hE hm.le
      _ = A * (δ * m) := by simp only [A]; ring
  -- the logarithm of the difference
  set d := 2 / m * δ with hd
  have hd0 : 0 < d := by positivity
  set W := fun z => softLog (P z / d)
  have hWc : ContDiffOn ℝ 1 W (ball 0 1) := contDiff_softLog.comp_contDiffOn (hPc.div_const _)
  have hWd : ∀ ρ ∈ Ico r 1, ∀ t ∈ Icc a b,
      ‖fderiv ℝ W (circleMap 0 ρ t)‖ ≤ g (circleMap 0 ρ t) := by
    intro ρ hρ t ht
    have hmz := hmw ρ hρ (hr.le.trans hρ.1) t ht
    have hz : circleMap (0 : ℂ) ρ t ∈ ball (0 : ℂ) 1 :=
      circleMap_mem_ball_one (by rw [abs_of_pos (hr.trans_le hρ.1)]; exact hρ.2) t
    set z := circleMap (0 : ℂ) ρ t
    have hPz : DifferentiableAt ℝ P z :=
      (hPc.differentiableOn one_ne_zero).differentiableAt (hB.mem_nhds hz)
    have hWz : fderiv ℝ W z = softLogDeriv (P z / d) • (d⁻¹ • fderiv ℝ P z) := by
      have h1 : HasFDerivAt (fun z => P z / d) (d⁻¹ • fderiv ℝ P z) z := by
        simpa [div_eq_inv_mul] using hPz.hasFDerivAt.const_mul d⁻¹
      exact ((hasDerivAt_softLog (P z / d)).comp_hasFDerivAt z h1).fderiv
    rcases le_or_gt (P z / d) 1 with hle | hgt
    · rw [hWz, softLogDeriv_eq_zero hle, zero_smul, norm_zero]
      exact Real.sqrt_nonneg _
    have hPd : d < P z := by rwa [one_lt_div hd0] at hgt
    have hP0 : 0 < P z := hd0.trans hPd
    have hdP : fderiv ℝ P z = σ • (fderiv ℝ p₁ z - fderiv ℝ p₀ z) := by
      have h1 := ((h.contDiffOn₁.1.differentiableOn (by simp)).differentiableAt
        (hB.mem_nhds hz)).hasFDerivAt
      have h0 := ((h.contDiffOn₀.1.differentiableOn (by simp)).differentiableAt
        (hB.mem_nhds hz)).hasFDerivAt
      exact ((h1.sub h0).const_mul σ).fderiv
    have hdPn : ‖fderiv ℝ P z‖ = ‖fderiv ℝ p₁ z - fderiv ℝ p₀ z‖ := by
      rw [hdP, norm_smul, Real.norm_eq_abs, hσa, one_mul]
    have hw0 := (hw.mem_Ioc z hz).1
    have hn : ‖fderiv ℝ W z‖ ≤ ‖fderiv ℝ P z‖ / P z := by
      rw [hWz, norm_smul, norm_smul, Real.norm_eq_abs, norm_inv, Real.norm_eq_abs, abs_of_pos hd0]
      calc |softLogDeriv (P z / d)| * (d⁻¹ * ‖fderiv ℝ P z‖)
          ≤ 1 / (P z / d) * (d⁻¹ * ‖fderiv ℝ P z‖) := by
            gcongr
            exact abs_softLogDeriv_le hgt.le
        _ = _ := by field_simp
    refine hn.trans (Real.le_sqrt_of_sq_le ?_)
    set R' := P z * w z with hR'
    have hR2 : 2 * δ ≤ R' := by
      calc 2 * δ = d * m := by rw [hd]; field_simp
        _ ≤ P z * w z := mul_le_mul hPd.le hmz hm.le hP0.le
    have hR0' : 0 < R' := mul_pos hP0 hw0
    have hc : δ / R' ^ 2 ≤ cutOffDeriv δ R' := by
      rw [cutOffDeriv, max_eq_left (by linarith)]
      have h1 : 1 / 2 ≤ 1 - δ / R' := by
        have : δ / R' ≤ 1 / 2 := by rw [div_le_iff₀ hR0']; linarith
        linarith
      have h2 : 0 < δ / R' ^ 2 := by positivity
      nlinarith
    have e1 : N z = cutOffDeriv δ R' * (w z ^ 3 * ‖fderiv ℝ P z‖ ^ 2) := by rw [hdPn]
    rw [e1, le_div_iff₀ hδm]
    calc (‖fderiv ℝ P z‖ / P z) ^ 2 * (δ * m) ≤ (‖fderiv ℝ P z‖ / P z) ^ 2 * (δ * w z) := by
          gcongr
      _ = δ / R' ^ 2 * (w z ^ 3 * ‖fderiv ℝ P z‖ ^ 2) := by rw [hR']; field_simp
      _ ≤ _ := by gcongr
  -- on a circle near the boundary it is zero
  set R₁ := max r ((R + 1) / 2)
  have hR₁ : R₁ ∈ Ico r 1 := ⟨le_max_left _ _, max_lt hr1 (by linarith)⟩
  have hW0 : ∀ t ∈ Icc a b, W (circleMap 0 R₁ t) = 0 := fun t ht => by
    have hz : circleMap (0 : ℂ) R₁ t ∈ ball (0 : ℂ) 1 :=
      circleMap_mem_ball_one (by rw [abs_of_pos (hr.trans_le hR₁.1)]; exact hR₁.2) t
    have h1 := hR _ hz (by
      rw [norm_circleMap_zero, abs_of_pos (hr.trans_le hR₁.1)]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have h2 := hmw R₁ hR₁ (hr.le.trans hR₁.1) t ht
    refine softLog_eq_zero ((div_le_one hd0).2 ?_)
    by_contra hcon
    have h3 := mul_le_mul (not_le.1 hcon).le h2 hm.le (hd0.trans (not_le.1 hcon)).le
    have h4 : d * m = 2 * δ := by rw [hd]; field_simp
    linarith
  have hrad := mul_integral_abs_sub_le hWc hgc (fun z => Real.sqrt_nonneg _) hgi hr hR₁.1 hR₁.2 ha
    hab.le hb fun ρ hρ t ht => hWd ρ ⟨hρ.1, hρ.2.trans_lt hR₁.2⟩ t ht
  rcases le_or_gt η 0 with hη0 | hη0
  · exact hη0.trans (by positivity)
  have hlow : (b - a) * (Real.log (η / d) - 1) ≤
      ∫ t in a..b, |W (circleMap 0 R₁ t) - W (circleMap 0 r t)| := by
    have hi : IntervalIntegrable (fun t => |W (circleMap 0 R₁ t) - W (circleMap 0 r t)|)
        volume a b := by
      have hc : ∀ ρ ∈ Ico r 1, Continuous fun t => W (circleMap 0 ρ t) := fun ρ hρ =>
        hWc.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun t =>
          circleMap_mem_ball_one (by rw [abs_of_pos (hr.trans_le hρ.1)]; exact hρ.2) t
      exact ((hc R₁ hR₁).sub (hc r ⟨le_rfl, hr1⟩)).abs.intervalIntegrable _ _
    have := intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_const (c := Real.log (η / d) - 1)) hi fun t ht => by
        rw [hW0 t ht, zero_sub, abs_neg]
        refine le_trans ?_ (le_abs_self _)
        have h1 : η / d ≤ P (circleMap 0 r t) / d := div_le_div_of_nonneg_right (hη t ht) hd0.le
        have h2 : 0 < η / d := div_pos hη0 hd0
        exact (sub_le_sub_right (Real.log_le_log h2 h1) 1).trans
          (log_sub_one_le_softLog (h2.trans_le h1))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have hba : 0 < b - a := sub_pos.2 hab
  have hfin : Real.log (η / d) ≤ D / (b - a) + 1 := by
    have h1 : (b - a) * (Real.log (η / d) - 1) ≤ D := by
      refine hlow.trans ((le_div_iff₀ hr).2 ?_)
      rw [mul_comm]
      exact hrad.trans hgI
    have : Real.log (η / d) - 1 ≤ D / (b - a) := by
      rw [le_div_iff₀ hba]
      linarith
    linarith
  rw [Real.log_le_iff_le_exp (div_pos hη0 hd0), div_le_iff₀ hd0] at hfin
  refine hfin.trans (le_of_eq ?_)
  rw [hd]
  ring

end IsWeight

end FurtherProofs.BorderedCells
