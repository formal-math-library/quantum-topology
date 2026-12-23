/-
Necks and ends of holomorphic curves of small energy.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Limits
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Stokes

/-!
# Necks and ends of curves with a gradient bound

The gradient of a bounded curve of small energy on a ball is bounded at its centre; this is a
hypothesis here.  Between two half circles about one point a bounded curve of small energy has
actions near zero, or it is near one translate of one cylinder: on short pieces by compactness,
where all neighbours are near the same cylinder, and so on the whole neck.  At a point where it is
not defined, and at infinity, a bounded curve of finite energy has an action that tends to zero, or
it tends to one translate of a cylinder.

The results on short pieces hold for sequences of targets whose limits lie in a setting.

## Main results

* `KnotContact.Compactness.IsLimitSetting.exists_window_limit`: limits of windows.
* `KnotContact.Compactness.IsLimitSetting.exists_isNearTranslate_of_bound`,
  `KnotContact.Compactness.IsSetting.exists_isNearTranslate_of_bound`: necks.
* `KnotContact.Compactness.IsSetting.exists_end_of_bound`,
  `KnotContact.Compactness.IsSetting.exists_end_infinity_of_bound`: ends.
* `KnotContact.Compactness.IsFamily.energy_eq_sub`: the energy between two half circles.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {S D : Set ℂ}

/-- Bounded curves of energy at most `e` on a ball of radius `r` have a gradient of at most `C / r`
at its centre. -/
def HasGradientBound (𝒯 : Set Target) (L : Set Phase) (R e C : ℝ) : Prop :=
  ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (z : ℂ) (r : ℝ), z ∈ upperHalf → 0 < r →
    IsBoundedCurve T L R upperHalf (ball z r) u →
      T.energy upperHalf (ball z r) u ≤ ENNReal.ofReal e → gradientSize upperHalf u z ≤ C / r

/-- A scaled target has the same gradient bound. -/
theorem HasGradientBound.scale {T : Target} {e C : ℝ} (hC : HasGradientBound {T} L R e C)
    (h : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT : T ∈ 𝒯) {s : ℝ} (hs : 0 < s) :
    HasGradientBound {T.scale s} L R e C := by
  rintro _ rfl u z r hz hr hu hE
  have hT' := h.scale_mem T hT s hs
  have hm : ∀ y ∈ ball z r, (0 : ℂ) + (1 : ℝ) * y ∈ ball z r ∧
      ((0 : ℂ) + (1 : ℝ) * y ∈ upperHalf ↔ y ∈ upperHalf) := by simp
  obtain ⟨h1, h2⟩ := hu.rescale hL (h.apply_apply _ hT') uniqueDiffOn_upperHalf one_pos hs
    isOpen_ball hm
  have h3 := Target.energy_rescale ((h.contDiffOn_weight _ hT').differentiableOn (by simp))
    uniqueDiffOn_upperHalf isClosed_upperHalf.measurableSet hu.contDiffOn hu.mapsTo one_pos hs
    isOpen_ball hm
  simp only [Target.scale_scale, mul_inv_cancel₀ hs.ne', Target.scale_one, zero_add,
    Complex.ofReal_one, one_mul, image_id'] at h1 h2 h3
  rw [← h2 z ⟨mem_ball_self hr, hz⟩]
  exact hC T rfl _ z r hz hr h1 (h3.trans_le hE)

theorem isOpen_annulus (x : ℂ) (r r' : ℝ) : IsOpen {z : ℂ | r < ‖z - x‖ ∧ ‖z - x‖ < r'} :=
  have h : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
  (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The half plane without the origin is connected. -/
theorem isPreconnected_upperHalf : IsPreconnected ({0}ᶜ ∩ upperHalf) := by
  have hI : Complex.I ∈ ({0}ᶜ ∩ upperHalf : Set ℂ) := ⟨Complex.I_ne_zero, by simp [upperHalf]⟩
  refine (StarConvex.isPathConnected (a := Complex.I) (fun z hz a b ha hb hab => ?_)
    hI).isConnected.isPreconnected
  have hz2 : 0 ≤ z.im := hz.2
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := congrArg Complex.im h0
    simp at h1
    have h2 := mul_nonneg hb hz2
    obtain rfl : a = 0 := by linarith
    obtain rfl : b = 1 := by linarith
    exact hz.1 (by simpa using h0)
  · show 0 ≤ (a • Complex.I + b • z).im
    simp
    positivity

/-- The action of a half circle on which a map is constant. -/
theorem Target.halfAction_eq_zero {T : Target} {w : ℂ → Phase} {y : Phase}
    (h : ∀ z ∈ upperHalf, z ≠ 0 → w z = y) {r : ℝ} (hr : 0 < r) : T.halfAction w 0 r = 0 := by
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have h1 := halfCircle_mem hr.le ht 0
  have h0 : ((0 : ℝ) : ℂ) + r * Complex.exp (t * Complex.I) ≠ 0 := by
    rw [Complex.ofReal_zero, zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have h2 : w =ᶠ[𝓝[upperHalf] (((0 : ℝ) : ℂ) + r * Complex.exp (t * Complex.I))] fun _ => y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with z
      hz hz0 using h z hz hz0
  have h3 : fderivWithin ℝ w upperHalf (((0 : ℝ) : ℂ) + r * Complex.exp (t * Complex.I)) = 0 := by
    rw [h2.fderivWithin_eq (h _ h1 h0), fderivWithin_const_apply]
  simp only [h3, form]
  simp

private theorem exists_window_limit_aux {T : ℕ → Target} (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    {e C : ℝ} (he : 0 < e) (hC : ∀ᶠ n in atTop, HasGradientBound {T n} L R e C) {u : ℕ → ℂ → Phase}
    (hu1 : ∀ n, ‖(u n Complex.I).2‖ = 1) (hu : ∀ n : ℕ, IsBoundedCurve (T n) L R upperHalf
      {z | (n + 2 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < n + 2} (u n))
    (hE : ∀ n : ℕ, (T n).energy upperHalf {z | (n + 2 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < n + 2} (u n) ≤
      ENNReal.ofReal (n + 1 : ℝ)⁻¹) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ y : Phase, y.2 ≠ 0 ∧ ∀ z ∈ upperHalf, z ≠ 0 →
          Tendsto (fun n => u (φ n) z) atTop (𝓝 y)) ∧
        Tendsto (fun n => (T (φ n)).halfAction (u (φ n)) 0 1) atTop (𝓝 0) ∨
      ∃ i, (∀ M ≥ 1, ∀ η > 0, ∀ᶠ n in atTop, IsNearTranslate (V.map i) η (u (φ n)) 0 M⁻¹ M) ∧
        Tendsto (fun n => (T (φ n)).halfAction (u (φ n)) 0 1) atTop (𝓝 (V.action i))) := by
  have hsub : ∀ z : ℂ, z ≠ 0 → ∀ᶠ n : ℕ in atTop,
      ball z (‖z‖ / 2) ⊆ {z | (n + 2 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < n + 2} := fun z hz => by
    have hz0 := norm_pos_iff.2 hz
    have h2 : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [h2.inv_tendsto_atTop.eventually_lt_const (half_pos hz0),
      h2.eventually_gt_atTop (2 * ‖z‖)] with n hn hn' y hy
    rw [mem_ball_iff_norm] at hy
    have h3 := norm_sub_norm_le z y
    have h4 := norm_sub_norm_le y z
    rw [norm_sub_rev] at h3
    exact ⟨hn.trans (by linarith), by linarith⟩
  have hA : ∀ n : ℕ, {z : ℂ | 2⁻¹ < ‖z‖ ∧ ‖z‖ < 2} ⊆ {z | (n + 2 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < n + 2} :=
    fun n z hz => ⟨(inv_anti₀ two_pos (by simp)).trans_lt hz.1, hz.2.trans_le (by simp)⟩
  have hE0 : Tendsto (fun n : ℕ => ENNReal.ofReal (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨T', hT', w, φ, hφ, hw, hTT', huw⟩ := h.isFamily.exists_subseq_isCurve
    h.isSetting.isLagrangianCone (Or.inr rfl) isOpen_compl_singleton isPreconnected_upperHalf h.mem
    (fun z hz => by
      have hz0 := norm_pos_iff.2 hz.1
      refine ⟨‖z‖ / 4, by positivity, C / (‖z‖ / 4), ?_⟩
      filter_upwards [hsub z hz.1, hE0.eventually_le_const (ENNReal.ofReal_pos.2 he), hC]
        with n hn hn' hC
      refine ⟨((hu n).mono isOpen_ball ((ball_subset_ball (by linarith)).trans hn)).toIsCurve,
        fun y hy => ?_⟩
      have hyz : ball y (‖z‖ / 4) ⊆ ball z (‖z‖ / 2) :=
        ball_subset_ball' (by linarith [mem_ball.1 hy.1])
      exact hC (T n) rfl (u n) y _ hy.2 (by positivity) ((hu n).mono isOpen_ball (hyz.trans hn))
        ((lintegral_mono_set (inter_subset_inter_left _ (hyz.trans hn))).trans
          ((hE n).trans hn')))
    (z₀ := Complex.I) ⟨Complex.I_ne_zero, by simp [upperHalf]⟩
    (K := closedBall 0 R ×ˢ sphere 0 1) ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
    (fun x hx => ne_zero_of_mem_unit_sphere (⟨x.2, hx.2⟩ : sphere (0 : Space) 1))
    (.of_forall fun n => ⟨mem_closedBall_zero_iff.2 ((hu n).norm_le _ ⟨hA n (by norm_num), by
      simp [upperHalf]⟩), mem_sphere_zero_iff_norm.2 (hu1 n)⟩)
  have hb : IsBoundedCurve T' L R upperHalf {0}ᶜ w := by
    refine ⟨hw, fun z hz => ?_⟩
    refine le_of_tendsto ((huw.tendsto_prod hw.contDiffOn hw.isOpen
      (fun _ => uniqueDiffWithinAt_upper) hz).1.comp (tendsto_const_prod hz)).fst_nhds.norm ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hsub z hz.1)] with n hn
    exact (hu _).norm_le z ⟨hn (mem_ball_self (half_pos (norm_pos_iff.2 hz.1))), hz.2⟩
  have hd := h.isFamily.density_eq_zero hT' hTT' hw (fun _ => uniqueDiffWithinAt_upper)
    upperHalf_subset_closure isClosed_upperHalf.measurableSet huw fun z hz =>
      ⟨‖z‖ / 2, half_pos (norm_pos_iff.2 hz.1), tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (hE0.comp hφ.tendsto_atTop) (.of_forall fun _ => zero_le) (by
          filter_upwards [hφ.tendsto_atTop.eventually (hsub z hz.1)] with n hn
          exact (lintegral_mono_set (inter_subset_inter_left _ hn)).trans (hE _))⟩
  have hact : Tendsto (fun n => (T (φ n)).halfAction (u (φ n)) 0 1) atTop
      (𝓝 (T'.halfAction w 0 1)) := by
    have hD : IsOpen {z : ℂ | 2⁻¹ < ‖z‖ ∧ ‖z‖ < 2} := by simpa using isOpen_annulus 0 2⁻¹ 2
    have hD0 : {z : ℂ | 2⁻¹ < ‖z‖ ∧ ‖z‖ < 2} ⊆ {0}ᶜ := fun z hz =>
      norm_pos_iff.1 ((inv_pos.2 two_pos).trans hz.1)
    have hw0 := hw.mono hD hD0
    refine (huw.mono hD0).tendsto_halfAction hw0.contDiffOn hw0.mapsTo (.of_forall fun n => ?_) hD
      hTT' (h.isFamily.contDiffOn_weight _ hT') (fun n => h.isFamily.contDiffOn_weight _ (h.mem _))
      tendsto_const_nhds tendsto_const_nhds one_pos ?_
    · have h1 := (hu (φ n)).mono hD (hA _)
      exact ⟨h1.contDiffOn, h1.mapsTo⟩
    · intro z _ hz
      rw [Complex.ofReal_zero, sub_zero] at hz
      rw [mem_ofPred_eq, hz]
      norm_num
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨y, hy⟩ | ⟨i, hi, s, hs, hwi⟩ := h.isSetting.exists_eq_or T'
    ((h.comp hφ).mem_of_tendsto hT' hTT') w hb fun z hz hz0 => hd z ⟨hz0, hz⟩
  · rw [Target.halfAction_eq_zero hy one_pos] at hact
    have hy0 : y.2 ≠ 0 := by
      rw [← hy Complex.I (by simp [upperHalf]) Complex.I_ne_zero]
      exact hw.mapsTo ⟨Complex.I_ne_zero, by simp [upperHalf]⟩
    refine .inl ⟨⟨y, hy0, fun z hz hz0 => ?_⟩, hact⟩
    rw [← hy z hz hz0]
    exact (huw.tendsto_prod hw.contDiffOn hw.isOpen (fun _ => uniqueDiffWithinAt_upper)
      ⟨hz0, hz⟩).1.comp (tendsto_const_prod ⟨hz0, hz⟩)
  · rw [hi] at hact
    refine .inr ⟨i, fun M hM η hη => ?_, hact⟩
    have hK : IsCompact ({z : ℂ | M⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ M} ∩ upperHalf) :=
      isCompact_of_isClosed_isBounded (((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).inter isClosed_upperHalf)
          (isBounded_closedBall.subset fun z hz => mem_closedBall_zero_iff.2 hz.1.2)
    have hM0 : 0 < M⁻¹ := inv_pos.2 (one_pos.trans_le hM)
    filter_upwards [huw.eventually_relDist_le hw.isOpen (fun _ => uniqueDiffWithinAt_upper)
      hw.contDiffOn hw.mapsTo hK (fun z hz => ⟨norm_pos_iff.1 (hM0.trans_le hz.1.1), hz.2⟩) hη]
      with n hn
    refine ⟨s, hs, fun z hz h1 h2 => ?_⟩
    rw [Complex.ofReal_zero, sub_zero] at h1 h2 ⊢
    rw [← hwi z hz (norm_pos_iff.1 (hM0.trans_le h1))]
    exact hn z ⟨⟨h1, h2⟩, hz⟩

/-- **Limits of windows.**  In the middle of longer and longer half annuli bounded curves whose
energies tend to zero have a subsequence that converges, up to scalings, to a constant or to a
cylinder, and so do the actions. -/
theorem IsLimitSetting.exists_window_limit {T : ℕ → Target} (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    {e C : ℝ} (he : 0 < e) (hC : ∀ᶠ n in atTop, HasGradientBound {T n} L R e C) {u : ℕ → ℂ → Phase}
    {x t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hu : ∀ n : ℕ, IsBoundedCurve (T n) L R upperHalf
      {z | t n / (n + 2) < ‖z - x n‖ ∧ ‖z - x n‖ < (n + 2) * t n} (u n))
    (hE : ∀ n : ℕ, (T n).energy upperHalf
      {z | t n / (n + 2) < ‖z - x n‖ ∧ ‖z - x n‖ < (n + 2) * t n} (u n) ≤
        ENNReal.ofReal (n + 1 : ℝ)⁻¹) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ (y : Phase) (s : ℕ → ℝ), y.2 ≠ 0 ∧ (∀ n, 0 < s n) ∧ ∀ z ∈ upperHalf, z ≠ 0 →
          Tendsto (fun n => scaleFibre (s n) (u (φ n) (x (φ n) + t (φ n) * z))) atTop (𝓝 y)) ∧
        Tendsto (fun n => (T (φ n)).halfAction (u (φ n)) (x (φ n)) (t (φ n))) atTop (𝓝 0) ∨
      ∃ i, (∀ M ≥ 1, ∀ η > 0, ∀ᶠ n in atTop, IsNearTranslate (V.map i) η (u (φ n)) (x (φ n))
          (t (φ n) / M) (M * t (φ n))) ∧
        Tendsto (fun n => (T (φ n)).halfAction (u (φ n)) (x (φ n)) (t (φ n))) atTop
          (𝓝 (V.action i))) := by
  have hD : ∀ n : ℕ, (fun z : ℂ => x n + t n * z) ⁻¹'
      {z | t n / (n + 2) < ‖z - x n‖ ∧ ‖z - x n‖ < (n + 2) * t n} =
        {z | (n + 2 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < n + 2} := fun n => by
    ext z
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg (ht n).le, div_eq_mul_inv, mul_lt_mul_iff_right₀ (ht n),
      mul_comm _ (t n), mul_lt_mul_iff_right₀ (ht n)]
  have hI : ∀ n, 0 < ‖(u n (x n + t n * Complex.I)).2‖ := fun n => by
    refine norm_pos_iff.2 ((hu n).mapsTo ⟨?_, (im_affine (x n) (t n) _).ge.trans'
      (by simpa using (ht n).le)⟩)
    refine (Set.ext_iff.1 (hD n) Complex.I).2 ?_
    rw [mem_ofPred_eq, Complex.norm_I]
    exact ⟨inv_lt_one_of_one_lt₀ (by linarith [n.cast_nonneg (α := ℝ)]),
      by linarith [n.cast_nonneg (α := ℝ)]⟩
  have hs := fun n => inv_pos.2 (hI n)
  have hact : ∀ n, ((T n).scale (‖(u n (x n + t n * Complex.I)).2‖⁻¹)⁻¹).halfAction
      (fun z => scaleFibre ‖(u n (x n + t n * Complex.I)).2‖⁻¹ (u n (x n + t n * z))) 0 1 =
        (T n).halfAction (u n) (x n) (t n) := fun n => by
    rw [Target.halfAction_scale (u := fun z => u n (x n + t n * z)) (hs n) one_pos,
      Target.halfAction_comp_affine (ht n) one_pos, mul_zero, add_zero, mul_one]
  have hL := h.isSetting.isLagrangianCone
  obtain ⟨φ, hφ, H⟩ := exists_window_limit_aux (h.scale fun n => inv_pos.2 (hs n)) he
    (hC.mono fun n hn => hn.scale h.isFamily hL (h.mem n) (inv_pos.2 (hs n)))
    (fun n => by rw [scaleFibre, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hI n).ne'])
    (fun n => hD n ▸ (hu n).comp_affine h.isFamily hL (h.mem n) (ht n) (x n) (hs n))
    fun n => hD n ▸ (Target.energy_comp_affine h.isFamily (h.mem n) (hu n).toIsCurve (ht n) (x n)
      (hs n)).trans_le (hE n)
  simp only [hact] at H
  refine ⟨φ, hφ, H.imp (fun ⟨⟨y, hy, H⟩, h0⟩ => ⟨⟨y, _, hy, fun n => hs (φ n), H⟩, h0⟩)
    fun ⟨i, H, hi⟩ => ⟨i, fun M hM η hη => (H M hM η hη).mono fun n hn => ?_, hi⟩⟩
  have h2 := (h.isSetting.isNearTranslate_comp_affine (ht _) (hs _)
    (inv_pos.2 (one_pos.trans_le hM))).1 hn
  rwa [mul_zero, add_zero, ← div_eq_mul_inv, mul_comm _ M] at h2

/-- **Windows.**  For large `n`, in the middle of a long half annulus a bounded curve for `T n` of
small energy has an action near zero, or it is near a translate of a cylinder. -/
theorem IsLimitSetting.exists_window {T : ℕ → Target} (h : IsLimitSetting 𝒯 𝒯₀ L R V T) {e C : ℝ}
    (he : 0 < e) (hC : ∀ᶠ n in atTop, HasGradientBound {T n} L R e C) {M η : ℝ} (hM : 1 ≤ M)
    (hη : 0 < η) : ∃ ε > 0, ∃ Λ ≥ 1, ∀ᶠ n in atTop, ∀ (u : ℂ → Phase) (x t : ℝ), 0 < t →
      IsBoundedCurve (T n) L R upperHalf {z | t / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * t} u →
      (T n).energy upperHalf {z | t / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * t} u ≤ ENNReal.ofReal ε →
      |(T n).halfAction u x t| ≤ η ∨ ∃ i, IsNearTranslate (V.map i) η u x (t / M) (M * t) ∧
        |(T n).halfAction u x t - V.action i| ≤ η := by
  by_contra! H
  obtain ⟨ψ, hψ, H⟩ := extraction_forall_of_frequently fun n : ℕ => H (n + 1 : ℝ)⁻¹ (by positivity)
    (n + 2) (by linarith [n.cast_nonneg (α := ℝ)])
  choose u x t ht hu hE hu2 hu3 using H
  obtain ⟨φ, -, ⟨-, hact⟩ | ⟨i, hi, hact⟩⟩ := (h.comp hψ).exists_window_limit he
    (hψ.tendsto_atTop.eventually hC) ht hu hE
  · obtain ⟨n, hn⟩ := (hact.abs.eventually_lt_const (abs_zero.trans_lt hη)).exists
    exact (hu2 _).not_ge hn.le
  · rw [← tendsto_sub_nhds_zero_iff] at hact
    obtain ⟨n, hn, hn'⟩ := ((hact.abs.eventually_lt_const (abs_zero.trans_lt hη)).and
      (hi M hM η hη)).exists
    exact (hu3 _ i hn').not_ge hn.le

/-- A curve that is near a translate of a cylinder is so on shorter pieces. -/
theorem IsNearTranslate.mono {W u : ℂ → Phase} {η η' x r r' r₁ r₁' : ℝ}
    (h : IsNearTranslate W η u x r r') (hη : η ≤ η') (h1 : r ≤ r₁) (h2 : r₁' ≤ r') :
    IsNearTranslate W η' u x r₁ r₁' :=
  h.imp fun _ hs => ⟨hs.1, fun z hz hz1 hz2 =>
    (hs.2 z hz (h1.trans hz1) (hz2.trans h2)).trans hη⟩

/-- A curve is near translates of one cylinder at most with a given action. -/
theorem IsSetting.exists_eq_of_isNearTranslate (h : IsSetting 𝒯 L R V) :
    ∃ η > 0, ∀ (i j : ι) (u : ℂ → Phase) (x t : ℝ), V.action i = V.action j → 0 < t →
      (∀ z ∈ upperHalf, t ≤ ‖z - x‖ → ‖z - x‖ ≤ 2 * t → u z ∈ punctured) →
        IsNearTranslate (V.map i) η u x t (2 * t) → IsNearTranslate (V.map j) η u x t (2 * t) →
          i = j := by
  obtain ⟨η, hη, H⟩ := h.exists_eq_of_near
  refine ⟨min (η / 5) (1 / 2), by positivity, fun i j u x t hij ht hu ⟨s, hs, h1⟩ ⟨s', hs', h2⟩ =>
    H i j hij (s⁻¹ * s') 0 t (by positivity) ht (by simpa using by positivity)
      fun w hw hw1 hw2 => ?_⟩
  have hz : w + x ∈ upperHalf := by simpa [upperHalf] using hw
  have h3 := hu _ hz (by simpa using hw1) (by simpa using hw2)
  have h4 := h1 _ hz (by simpa using hw1) (by simpa using hw2)
  have h5 := h2 _ hz (by simpa using hw1) (by simpa using hw2)
  rw [add_sub_cancel_right] at h4 h5
  have hw0 : w ≠ 0 := norm_pos_iff.1 (ht.trans_le hw1)
  have hi : (scaleFibre s (V.map i w)).2 ≠ 0 := smul_ne_zero hs.ne' (h.map_snd_ne_zero i hw hw0)
  have hj : (scaleFibre s' (V.map j w)).2 ≠ 0 := smul_ne_zero hs'.ne' (h.map_snd_ne_zero j hw hw0)
  have h6 := relDist_le_two_mul h3 hi (h4.trans (min_le_right _ _))
  have h7 := relDist_le h3 hj (scaleFibre s (V.map i w))
  rw [Complex.ofReal_zero, sub_zero, ← relDist_scaleFibre hs, scaleFibre_scaleFibre, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]
  have h8 := h4.trans (min_le_left _ _)
  have h9 := h5.trans (min_le_left _ _)
  have h10 := h5.trans (min_le_right _ _)
  have h11 := relDist_nonneg (u (w + x)) (scaleFibre s' (V.map j w))
  have h12 := relDist_nonneg (u (w + x)) (scaleFibre s (V.map i w))
  nlinarith

/-- **The actions of two half circles about one point** differ by the energy between them. -/
theorem IsFamily.energy_eq_sub (h : IsFamily 𝒯) (hL : IsLagrangianCone L) {T : Target} (hT : T ∈ 𝒯)
    {u : ℂ → Phase} (hu : IsCurve T.acs L upperHalf D u) {x r r' : ℝ} (hr : 0 < r) (hr' : r ≤ r')
    (hD : ∀ z ∈ upperHalf, r ≤ ‖z - x‖ → ‖z - x‖ ≤ r' → z ∈ D) :
    T.halfAction u x r ≤ T.halfAction u x r' ∧
      T.energy upperHalf {z | r < ‖z - x‖ ∧ ‖z - x‖ < r'} u =
        ENNReal.ofReal (T.halfAction u x r' - T.halfAction u x r) := by
  obtain rfl | hr' := hr'.eq_or_lt
  · have h1 : {z : ℂ | r < ‖z - x‖ ∧ ‖z - x‖ < r} = ∅ :=
      eq_empty_of_forall_notMem fun z hz => hz.1.not_gt hz.2
    simp [h1, Target.energy]
  · have h1 := h.energy_eq hL hT hu (κ := Unit) (x := x) (r := r') (p := fun _ => x)
      (s := fun _ => r) (hr.trans hr') (fun _ => hr) (fun _ => by simpa using hr')
      (fun i j hij => (hij rfl).elim) fun z hz => hD z hz.2
        (by simpa [dist_eq_norm] using hz.1.2) (mem_closedBall_iff_norm.1 hz.1.1)
    have h2 : ball (x : ℂ) r' \ ⋃ _ : Unit, closedBall (x : ℂ) r =
        {z : ℂ | r < ‖z - x‖ ∧ ‖z - x‖ < r'} := by
      ext z
      simp [dist_eq_norm, and_comm]
    rwa [h2, Finset.univ_unique, Finset.sum_singleton] at h1

/-- **Necks.**  For large `n`, a bounded curve for `T n` of small energy between two half circles
about `x` has actions near zero there, or it is near translates of one cylinder on short pieces. -/
theorem IsLimitSetting.exists_isNearTranslate_of_bound {T : ℕ → Target}
    (h : IsLimitSetting 𝒯 𝒯₀ L R V T) {e C : ℝ} (he : 0 < e)
    (hC : ∀ᶠ n in atTop, HasGradientBound {T n} L R e C) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ Λ ≥ 1, ∀ᶠ n in atTop, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r → r ≤ r' →
      IsBoundedCurve (T n) L R upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u →
      (T n).energy upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u ≤ ENNReal.ofReal ε →
      (∀ t ∈ Icc r r', |(T n).halfAction u x t| ≤ η) ∨
        ∃ i, ∀ t ∈ Icc r r', IsNearTranslate (V.map i) η u x (t / 2) (2 * t) ∧
          |(T n).halfAction u x t - V.action i| ≤ η := by
  have := h.isSetting.finite
  obtain ⟨η₀, hη₀, H₀⟩ := h.isSetting.exists_eq_of_isNearTranslate
  -- a small constant
  have hsmall : ∀ a : ℝ, 0 < a → ∀ᶠ δ : ℝ in 𝓝[>] 0, 3 * δ < a := fun a ha =>
    mem_nhdsWithin_of_mem_nhds (((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero 3)).eventually (gt_mem_nhds ha))
  obtain ⟨δ, ⟨⟨hδη, hδ₀⟩, hδV⟩, hδ⟩ := ((((hsmall η hη).and (hsmall η₀ hη₀)).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      hsmall |V.action i - V.action j| (abs_pos.2 (sub_ne_zero.2 hij)))).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨ε, hε, Λ, hΛ, hW⟩ := h.exists_window he hC one_le_two hδ
  refine ⟨min ε δ, lt_min hε hδ, max Λ 3, hΛ.trans (le_max_left _ _),
    hW.mono fun n hW u x r r' hr hrr' hu hE => ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hsub : ∀ t ∈ Icc r r', {z : ℂ | t / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * t} ⊆
      {z | r / max Λ 3 < ‖z - x‖ ∧ ‖z - x‖ < max Λ 3 * r'} := fun t ht z hz =>
    ⟨(div_le_div₀ (hr.le.trans ht.1) ht.1 hΛ0 (le_max_left _ _)).trans_lt hz.1, hz.2.trans_le
      (mul_le_mul (le_max_left _ _) ht.2 (hr.le.trans ht.1) (hΛ0.le.trans (le_max_left _ _)))⟩
  have hsub' : ∀ z : ℂ, r / 2 ≤ ‖z - x‖ → ‖z - x‖ ≤ 2 * r' →
      z ∈ {z : ℂ | r / max Λ 3 < ‖z - x‖ ∧ ‖z - x‖ < max Λ 3 * r'} := fun z h1 h2 =>
    ⟨(div_lt_div_of_pos_left hr two_pos (lt_max_of_lt_right (by norm_num))).trans_le h1,
      h2.trans_lt (mul_lt_mul_of_pos_right (lt_max_of_lt_right (by norm_num)) (hr.trans_le hrr'))⟩
  -- the actions differ by little
  have hA' : ∀ t ∈ Icc r r', ∀ t' ∈ Icc r r', t ≤ t' →
      |(T n).halfAction u x t - (T n).halfAction u x t'| ≤ δ := fun t ht t' ht' htt' => by
    obtain ⟨h1, h2⟩ := h.isFamily.energy_eq_sub h.isSetting.isLagrangianCone (h.mem n) hu.toIsCurve
      (hr.trans_le ht.1) htt' fun z _ h1 h2 =>
        hsub' z (by linarith [ht.1]) (by linarith [ht'.2, hr])
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), ← ENNReal.ofReal_le_ofReal_iff hδ.le, ← h2]
    refine (lintegral_mono_set (inter_subset_inter_left _ fun z hz => hsub' z ?_ ?_)).trans
      (hE.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    · linarith [ht.1, hz.1]
    · linarith [ht'.2, hz.2, hr]
  have hA : ∀ t ∈ Icc r r', ∀ t' ∈ Icc r r',
      |(T n).halfAction u x t - (T n).halfAction u x t'| ≤ δ := fun t ht t' ht' =>
    (le_total t t').elim (hA' t ht t' ht') fun h1 =>
      (abs_sub_comm _ _).trans_le (hA' t' ht' t ht h1)
  -- the windows
  have hW' : ∀ t ∈ Icc r r', |(T n).halfAction u x t| ≤ δ ∨ ∃ i,
      IsNearTranslate (V.map i) δ u x (t / 2) (2 * t) ∧
        |(T n).halfAction u x t - V.action i| ≤ δ := fun t ht =>
    hW u x t (hr.trans_le ht.1) (hu.mono (isOpen_annulus _ _ _) (hsub t ht))
      ((lintegral_mono_set (inter_subset_inter_left _ (hsub t ht))).trans (hE.trans
        (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
  by_cases h0 : ∃ t ∈ Icc r r', |(T n).halfAction u x t| ≤ δ
  · obtain ⟨t₀, ht₀, h0⟩ := h0
    refine Or.inl fun t ht => ?_
    have h1 := hA t ht t₀ ht₀
    have h2 := abs_sub_abs_le_abs_sub ((T n).halfAction u x t) ((T n).halfAction u x t₀)
    linarith
  push Not at h0
  have hW'' : ∀ t ∈ Icc r r', ∃ i, IsNearTranslate (V.map i) δ u x (t / 2) (2 * t) ∧
      |(T n).halfAction u x t - V.action i| ≤ δ :=
    fun t ht => (hW' t ht).resolve_left (h0 t ht).not_ge
  have : Nonempty ι := ⟨(hW'' r ⟨le_rfl, hrr'⟩).choose⟩
  choose! i hi hi' using hW''
  have hact : ∀ t ∈ Icc r r', ∀ t' ∈ Icc r r', V.action (i t) = V.action (i t') := by
    intro t ht t' ht'
    by_contra hne
    have h1 := hδV _ _ hne
    have h2 := hi' t ht
    have h3 := hi' t' ht'
    have h4 := hA t ht t' ht'
    rw [abs_le] at h2 h3 h4
    exact h1.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)
  have hnext : ∀ t ∈ Icc r r', ∀ t' ∈ Icc r r', t ≤ t' → t' ≤ 2 * t → i t = i t' :=
    fun t ht t' ht' h1 h2 => H₀ _ _ u x t (hact t ht t' ht') (hr.trans_le ht.1)
      (fun z hz h3 h4 => hu.mapsTo ⟨hsub' z (by linarith [ht.1]) (by linarith [ht.2]), hz⟩)
      ((hi t ht).mono (by linarith) (by linarith [ht.1]) le_rfl)
      ((hi t' ht').mono (by linarith) (by linarith) (by linarith))
  have hind : ∀ k : ℕ, ∀ t ∈ Icc r r', t ≤ 2 ^ k * r → i r = i t := fun k => by
    induction k with
    | zero =>
      intro t ht h1
      rw [le_antisymm (by simpa using h1) ht.1]
    | succ k ih =>
      intro t ht h1
      rcases le_total t (2 * r) with h2 | h2
      · exact hnext r ⟨le_rfl, hrr'⟩ t ht ht.1 h2
      · have h3 : t / 2 ∈ Icc r r' := ⟨by linarith, by linarith [ht.1, ht.2]⟩
        exact (ih _ h3 (by rw [pow_succ] at h1; linarith)).trans
          (hnext _ h3 t ht (by linarith [ht.1]) (by linarith))
  refine Or.inr ⟨i r, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / r) one_lt_two
  rw [hind k t ht ((div_le_iff₀ hr).1 hk.le)]
  exact ⟨(hi t ht).mono (by linarith) le_rfl le_rfl, (hi' t ht).trans (by linarith)⟩

/-- **Necks.**  A bounded curve of small energy between two half circles about `x` has actions near
zero there, or it is near one translate of one cylinder. -/
theorem IsSetting.exists_isNearTranslate_of_bound (h : IsSetting 𝒯 L R V) {e C : ℝ} (he : 0 < e)
    (hC : HasGradientBound 𝒯 L R e C) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ Λ ≥ 1, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r → r ≤ r' →
      IsBoundedCurve T L R upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u →
      T.energy upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u ≤ ENNReal.ofReal ε →
      (∀ t ∈ Icc r r', |T.halfAction u x t| ≤ η) ∨
        ∃ i, IsNearTranslate (V.map i) η u x r r' ∧
          ∀ t ∈ Icc r r', |T.halfAction u x t - V.action i| ≤ η := by
  have := h.finite
  choose η' hη' H' using fun i => h.stiff i η hη
  have hsmall : ∀ a : ℝ, 0 < a → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < a := fun a ha =>
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
  obtain ⟨δ, ⟨hδη, hδ'⟩, hδ⟩ := (((hsmall η hη).and (eventually_all.2 fun i =>
    hsmall _ (hη' i))).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  by_contra! H
  choose T hT u x r r' hr hrr' hu hE hu1 hu2 using fun n : ℕ =>
    H (n + 1 : ℝ)⁻¹ (by positivity) (n + 2) (by linarith [n.cast_nonneg (α := ℝ)])
  obtain ⟨ε, hε, Λ, hΛ, hW⟩ := (h.isLimitSetting hT).exists_isNearTranslate_of_bound he
    (.of_forall fun n _ hn => hC _ (hn ▸ hT n)) hδ
  obtain ⟨n, ⟨hW, hΛn⟩, hεn⟩ := ((hW.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop Λ)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε)).exists
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hr' := (hr n).trans_le (hrr' n)
  have hsub : {z : ℂ | r n / Λ < ‖z - x n‖ ∧ ‖z - x n‖ < Λ * r' n} ⊆
      {z | r n / (n + 2) < ‖z - x n‖ ∧ ‖z - x n‖ < (n + 2) * r' n} := fun z hz =>
    ⟨(div_le_div_of_nonneg_left (hr n).le hΛ0 (by linarith)).trans_lt hz.1,
      hz.2.trans_le (mul_le_mul_of_nonneg_right (by linarith) hr'.le)⟩
  rw [one_div] at hεn
  obtain h0 | ⟨i, hi⟩ := hW (u n) (x n) (r n) (r' n) (hr n) (hrr' n)
    ((hu n).mono (isOpen_annulus _ _ _) hsub) ((lintegral_mono_set (inter_subset_inter_left _
      hsub)).trans ((hE n).trans (ENNReal.ofReal_le_ofReal hεn)))
  · obtain ⟨t, ht, h1⟩ := hu1 n
    exact h1.not_ge ((h0 t ht).trans hδη.le)
  · obtain ⟨t, ht, h1⟩ := hu2 n i (by
      rcases le_total (2 * r n) (r' n) with h2 | h2
      · refine H' i (T n) (hT n) (u n) (x n) (r n) (r' n) (hr n) h2
          ((hu n).mono (isOpen_annulus _ _ _) fun z hz => ⟨?_, ?_⟩) fun t h3 h4 =>
            (hi t ⟨h3, by linarith [hr n]⟩).1.mono (hδ' i).le (by linarith [hr n]) le_rfl
        · exact (div_le_div_of_nonneg_left (hr n).le two_pos (by simp)).trans_lt hz.1
        · exact hz.2.trans_le (mul_le_mul_of_nonneg_right (by simp) hr'.le)
      · exact (hi (r n) ⟨le_rfl, hrr' n⟩).1.mono hδη.le (by linarith [hr n]) h2)
    exact h1.not_ge ((hi t ht).2.trans hδη.le)

/-- The size of a covector that is near a multiple of another one. -/
theorem abs_log_sub_le {x y : Phase} (hy : y.2 ≠ 0) {s η : ℝ} (hs : 0 < s) (hη : η ≤ 1 / 2)
    (h : relDist x (scaleFibre s y) ≤ η) :
    |Real.log ‖x.2‖ - Real.log ‖y.2‖ - Real.log s| ≤ 2 * η := by
  have hN : 0 < s * ‖y.2‖ := mul_pos hs (norm_pos_iff.2 hy)
  have h1 : |‖x.2‖ - s * ‖y.2‖| ≤ η * (s * ‖y.2‖) := by
    have h2 := norm_snd_sub_le (y := scaleFibre s y) (smul_ne_zero hs.ne' hy) x
    have h3 : ‖(scaleFibre s y).2‖ = s * ‖y.2‖ := by
      rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le]
    rw [← h3]
    exact (abs_norm_sub_norm_le _ _).trans (h2.trans (by gcongr))
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hx : 0 < ‖x.2‖ := by nlinarith
  have h4 : Real.log ‖x.2‖ - Real.log ‖y.2‖ - Real.log s = Real.log (‖x.2‖ / (s * ‖y.2‖)) := by
    rw [Real.log_div hx.ne' hN.ne', Real.log_mul hs.ne' (norm_ne_zero_iff.2 hy)]
    ring
  have h5 := Real.log_le_sub_one_of_pos (div_pos hx hN)
  have h6 := Real.one_sub_inv_le_log_of_pos (div_pos hx hN)
  have h7 : ‖x.2‖ / (s * ‖y.2‖) - 1 ≤ η := by
    rw [div_sub_one hN.ne', div_le_iff₀ hN]
    exact h3
  have h9 : 0 ≤ η := (relDist_nonneg _ _).trans h
  have h8 : (‖x.2‖ / (s * ‖y.2‖))⁻¹ - 1 ≤ 2 * η := by
    rw [inv_div, div_sub_one hx.ne', div_le_iff₀ hx]
    have h10 := mul_nonneg (sub_nonneg.2 hη) hN.le
    have h11 : 0 ≤ η * (2 * ‖x.2‖ - s * ‖y.2‖) := mul_nonneg h9 (by linarith)
    linarith
  rw [h4]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Near the end of a curve along which all necks are near translates of one cylinder, it tends to
one translate. -/
theorem IsSetting.exists_tendsto_of_isNearTranslate (h : IsSetting 𝒯 L R V) {w : ℂ → Phase} {a : ℝ}
    {i : ι} {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ t in l, 0 < t)
    (H : ∀ η > 0, ∃ U ∈ l, ∀ t ∈ U, ∀ t' ∈ U, t ≤ t' → IsNearTranslate (V.map i) η w a t t') :
    ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a))))
      (comap (fun z : ℂ => ‖z - a‖) l ⊓ 𝓟 upperHalf) (𝓝 0) := by
  set F := comap (fun z : ℂ => ‖z - a‖) l ⊓ 𝓟 upperHalf
  have hF : F.NeBot := comap_inf_principal_neBot_of_image_mem ‹_› (by
    filter_upwards [hl] with t ht
    refine ⟨a + t, by simp [upperHalf], ?_⟩
    simp [abs_of_pos ht])
  let g : ℂ → ℝ := fun z => Real.log ‖(w z).2‖ - Real.log ‖(V.map i (z - a)).2‖
  have key : ∀ η > 0, η ≤ 1 / 2 → ∃ B ∈ F, ∀ z ∈ B, ∀ z' ∈ B, ∃ s : ℝ, 0 < s ∧
      relDist (w z) (scaleFibre s (V.map i (z - a))) ≤ η ∧ |g z - Real.log s| ≤ 2 * η ∧
        |g z' - Real.log s| ≤ 2 * η ∧ z ∈ upperHalf ∧ z - a ≠ 0 := by
    intro η hη hη'
    obtain ⟨U, hU, hU'⟩ := H η hη
    refine ⟨{z : ℂ | ‖z - a‖ ∈ U ∧ 0 < ‖z - a‖} ∩ upperHalf, inter_mem_inf (preimage_mem_comap
      (inter_mem hU hl)) (mem_principal_self _), fun z hz z' hz' => ?_⟩
    obtain ⟨s, hs, hs'⟩ := hU' (min ‖z - a‖ ‖z' - a‖) (min_rec' (· ∈ U) hz.1.1 hz'.1.1)
      (max ‖z - a‖ ‖z' - a‖) (max_rec' (· ∈ U) hz.1.1 hz'.1.1) min_le_max
    have h1 := hs' z hz.2 (min_le_left _ _) (le_max_left _ _)
    have h2 := hs' z' hz'.2 (min_le_right _ _) (le_max_right _ _)
    have h3 : ∀ z : ℂ, z ∈ upperHalf → 0 < ‖z - a‖ → (V.map i (z - a)).2 ≠ 0 := fun z hz hz0 =>
      h.map_snd_ne_zero i (by simpa [upperHalf] using hz) (norm_pos_iff.1 hz0)
    exact ⟨s, hs, h1, abs_log_sub_le (h3 z hz.2 hz.1.2) hs hη' h1,
      abs_log_sub_le (h3 z' hz'.2 hz'.1.2) hs hη' h2, hz.2, norm_pos_iff.1 hz.1.2⟩
  obtain ⟨c, hc⟩ : ∃ c, Tendsto g F (𝓝 c) := by
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨hF.map g, fun ε hε => ?_⟩
    obtain ⟨B, hB, hB'⟩ := key (min (ε / 8) (1 / 2)) (by positivity) (min_le_right _ _)
    refine ⟨g '' B, image_mem_map hB, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    obtain ⟨s, -, -, h1, h2⟩ := hB' z hz z' hz'
    rw [Real.dist_eq]
    have h3 := min_le_left (ε / 8) (1 / 2)
    rw [abs_le] at h1 h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨Real.exp c, Real.exp_pos c, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have hη : 0 < min (ε / 9) (1 / 6) := by positivity
  obtain ⟨B, hB, hB'⟩ := key _ hη ((min_le_right _ _).trans (by norm_num))
  filter_upwards [hB, Metric.tendsto_nhds.1 hc _ hη] with z hz hz'
  obtain ⟨s, hs, h1, h2, -, hzu, hz0⟩ := hB' z hz z hz
  have h3 : (V.map i (z - a)).2 ≠ 0 := h.map_snd_ne_zero i (by simpa [upperHalf] using hzu) hz0
  have h4 := relDist_le (y := scaleFibre s (V.map i (z - a)))
    (z := scaleFibre (Real.exp c) (V.map i (z - a))) (smul_ne_zero hs.ne' h3)
    (smul_ne_zero (Real.exp_ne_zero c) h3) (w z)
  have h5 := min_le_left (ε / 9) (1 / 6)
  have h6 := min_le_right (ε / 9) (1 / 6)
  have h7 : |s / Real.exp c - 1| ≤ 6 * min (ε / 9) (1 / 6) := by
    rw [Real.dist_eq] at hz'
    have h8 : |Real.log s - c| ≤ 3 * min (ε / 9) (1 / 6) := by
      rw [abs_le] at h2 ⊢
      rw [abs_lt] at hz'
      exact ⟨by linarith, by linarith⟩
    have h9 := Real.abs_exp_sub_one_le (h8.trans (by linarith))
    rw [Real.exp_sub, Real.exp_log hs] at h9
    linarith
  rw [relDist_scaleFibre_self h3 s (Real.exp_pos c)] at h4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (relDist_nonneg _ _)]
  nlinarith [abs_nonneg (s / Real.exp c - 1), relDist_nonneg (w z) (scaleFibre s (V.map i (z - a)))]

/-- The end of a curve whose necks are near cylinders or have small actions. -/
theorem IsSetting.exists_tendsto_of_forall (h : IsSetting 𝒯 L R V) {T : Target} {w : ℂ → Phase}
    {a : ℝ} {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ t in l, 0 < t)
    (H : ∀ η > 0, ∃ U ∈ l, ∀ t ∈ U, ∀ t' ∈ U, t ≤ t' →
      (∀ τ ∈ Icc t t', |T.halfAction w a τ| ≤ η) ∨ ∃ i, IsNearTranslate (V.map i) η w a t t' ∧
        ∀ τ ∈ Icc t t', |T.halfAction w a τ - V.action i| ≤ η) :
    Tendsto (T.halfAction w a) l (𝓝 0) ∨ ∃ i, Tendsto (T.halfAction w a) l (𝓝 (V.action i)) ∧
      ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a))))
        (comap (fun z : ℂ => ‖z - a‖) l ⊓ 𝓟 upperHalf) (𝓝 0) := by
  have := h.finite
  by_cases h0 : Tendsto (T.halfAction w a) l (𝓝 0)
  · exact Or.inl h0
  obtain ⟨i, hi⟩ : ∃ i, ∀ η > 0, ∃ U ∈ l, ∀ t ∈ U, ∀ t' ∈ U, t ≤ t' →
      IsNearTranslate (V.map i) η w a t t' ∧
        ∀ τ ∈ Icc t t', |T.halfAction w a τ - V.action i| ≤ η := by
    by_contra! hne
    choose η hη hne using hne
    obtain ⟨η₀, hη₀, h0⟩ : ∃ η₀ > 0, ∃ᶠ t in l, η₀ ≤ |T.halfAction w a t| := by
      simpa [Metric.tendsto_nhds, Real.dist_eq] using h0
    have hsmall : ∀ b : ℝ, 0 < b → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < b := fun b hb =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)
    obtain ⟨δ, ⟨hδ₀, hδη⟩, hδ⟩ := (((hsmall η₀ hη₀).and (eventually_all.2 fun i =>
      hsmall (η i) (hη i))).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    obtain ⟨U, hU, hU'⟩ := H δ hδ
    obtain ⟨t₀, ht₀, ht₀U⟩ := (h0.and_eventually hU).exists
    choose t ht t' ht' htt' hne using fun i => hne i U hU
    obtain ⟨m, hm, hm'⟩ := exists_min_image _ id ((finite_range t).insert t₀) (insert_nonempty _ _)
    obtain ⟨m', hM, hM'⟩ :=
      exists_max_image _ id ((finite_range t').insert t₀) (insert_nonempty _ _)
    have h1 := hm' t₀ (mem_insert _ _)
    have h2 := hM' t₀ (mem_insert _ _)
    have h3 := fun i => hm' (t i) (mem_insert_of_mem _ (mem_range_self i))
    have h4 := fun i => hM' (t' i) (mem_insert_of_mem _ (mem_range_self i))
    rcases hU' m (insert_subset ht₀U (range_subset_iff.2 ht) hm) m'
      (insert_subset ht₀U (range_subset_iff.2 ht') hM) (h1.trans h2) with h5 | ⟨i, h5, h6⟩
    · exact (h5 t₀ ⟨h1, h2⟩).not_gt (hδ₀.trans_le ht₀)
    · obtain ⟨τ, hτ, h7⟩ := hne i (h5.mono (hδη i).le (h3 i) (h4 i))
      exact (h6 τ ⟨(h3 i).trans hτ.1, hτ.2.trans (h4 i)⟩).not_gt ((hδη i).trans h7)
  refine Or.inr ⟨i, Metric.tendsto_nhds.2 fun ε hε => ?_, h.exists_tendsto_of_isNearTranslate hl
    fun η hη => ?_⟩
  · obtain ⟨U, hU, hU'⟩ := hi (ε / 2) (half_pos hε)
    filter_upwards [hU] with t ht
    exact ((hU' t ht t ht le_rfl).2 t ⟨le_rfl, le_rfl⟩).trans_lt (half_lt_self hε)
  · obtain ⟨U, hU, hU'⟩ := hi η hη
    exact ⟨U, hU, fun t ht t' ht' htt' => (hU' t ht t' ht' htt').1⟩

/-- The energy in small sets. -/
theorem Target.exists_energy_le {T : Target} {w : ℂ → Phase} (hS : MeasurableSet S)
    (hE : T.energy S D w ≠ ⊤) {s : ℕ → Set ℂ} (hs : ∀ n, IsOpen (s n)) (hm : Antitone s)
    (h0 : s 0 ⊆ D) (hi : ⋂ n, s n = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, T.energy S (s n) w ≤ ENNReal.ofReal ε := by
  have h1 : ∀ n, MeasurableSet (s n ∩ S) := fun n => (hs n).measurableSet.inter hS
  have h2 := tendsto_measure_iInter_atTop
    (μ := volume.withDensity fun z => ENNReal.ofReal (T.density S w z))
    (fun n => (h1 n).nullMeasurableSet) (fun m n hmn => inter_subset_inter_left _ (hm hmn)) ⟨0, by
      rw [withDensity_apply _ (h1 0)]
      exact ne_top_of_le_ne_top hE (lintegral_mono_set (inter_subset_inter_left _ h0))⟩
  rw [← iInter_inter, hi, empty_inter, measure_empty] at h2
  obtain ⟨n, hn⟩ := (h2.eventually_le_const (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨n, (withDensity_apply _ (h1 n)).ge.trans hn⟩

/-- The energy near a point of the real line. -/
theorem Target.exists_energy_annulus_le {T : Target} {w : ℂ → Phase} {a r : ℝ} (hr : 0 < r)
    (hE : T.energy upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) w ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ q > 0, {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < q} ⊆ ball (a : ℂ) r \ {(a : ℂ)} ∧
      T.energy upperHalf {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < q} w ≤ ENNReal.ofReal ε := by
  have hsub : ∀ n : ℕ, {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < r / (n + 1)} ⊆
      ball (a : ℂ) r \ {(a : ℂ)} := fun n z hz =>
    ⟨mem_ball_iff_norm.2 (hz.2.trans_le (div_le_self hr.le (by simp))),
      sub_ne_zero.1 (norm_pos_iff.1 hz.1)⟩
  obtain ⟨n, hn⟩ := Target.exists_energy_le isClosed_upperHalf.measurableSet hE
    (s := fun n => {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < r / (n + 1)}) (fun n => isOpen_annulus _ _ _)
    (fun m n hmn z hz => ⟨hz.1, hz.2.trans_le (by gcongr)⟩) (hsub 0)
    (eq_empty_of_forall_notMem fun z hz => by
      have h1 := mem_iInter.1 hz
      have h2 : Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
      obtain ⟨n, hn⟩ := (h2.eventually_lt_const (h1 0).1).exists
      exact (h1 n).2.not_gt hn) hε
  exact ⟨r / (n + 1), by positivity, hsub n, hn⟩

/-- **Ends.**  At a point of the real line where a bounded curve of finite energy is not defined,
its action tends to zero, or it tends to a translate of a cylinder. -/
theorem IsSetting.exists_end_of_bound (h : IsSetting 𝒯 L R V) {e C : ℝ} (he : 0 < e)
    (hC : HasGradientBound 𝒯 L R e C) {T : Target} (hT : T ∈ 𝒯) {w : ℂ → Phase} {a r : ℝ}
    (hr : 0 < r) (hw : IsBoundedCurve T L R upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) w)
    (hE : T.energy upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) w ≠ ⊤) :
    Tendsto (T.halfAction w a) (𝓝[>] 0) (𝓝 0) ∨
      ∃ i, Tendsto (T.halfAction w a) (𝓝[>] 0) (𝓝 (V.action i)) ∧ ∃ s : ℝ, 0 < s ∧
        Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a))))
          (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0) := by
  refine (h.exists_tendsto_of_forall (l := 𝓝[>] 0) self_mem_nhdsWithin fun η hη => ?_).imp_right
    fun ⟨i, hi, s, hs, H⟩ => ⟨i, hi, s, hs, H.mono_left ?_⟩
  · obtain ⟨ε, hε, Λ, hΛ, H⟩ := h.exists_isNearTranslate_of_bound he hC hη
    have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
    obtain ⟨q, hq, hqr, hqE⟩ := Target.exists_energy_annulus_le hr hE hε
    refine ⟨Ioo 0 (q / Λ), Ioo_mem_nhdsGT (by positivity), fun t ht t' ht' htt' => ?_⟩
    have h1 : {z : ℂ | t / Λ < ‖z - a‖ ∧ ‖z - a‖ < Λ * t'} ⊆ {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < q} :=
      fun z hz => ⟨(div_pos ht.1 hΛ0).trans hz.1, hz.2.trans ((lt_div_iff₀' hΛ0).1 ht'.2)⟩
    exact H T hT w a t t' ht.1 htt' (hw.mono (isOpen_annulus _ _ _) (h1.trans hqr))
      ((lintegral_mono_set (inter_subset_inter_left _ h1)).trans hqE)
  · refine le_inf (tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
      (le_principal_iff.2 (mem_of_superset self_mem_nhdsWithin sdiff_subset))
    · exact ((by fun_prop : Continuous fun z : ℂ => ‖z - a‖).tendsto' _ _ (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.2 (sub_ne_zero.2 hz.2)

/-- The same at infinity. -/
theorem IsSetting.exists_end_infinity_of_bound (h : IsSetting 𝒯 L R V) {e C : ℝ} (he : 0 < e)
    (hC : HasGradientBound 𝒯 L R e C) {T : Target} (hT : T ∈ 𝒯) {w : ℂ → Phase} {r : ℝ}
    (hw : IsBoundedCurve T L R upperHalf (closedBall 0 r)ᶜ w)
    (hE : T.energy upperHalf (closedBall 0 r)ᶜ w ≠ ⊤) :
    Tendsto (T.halfAction w 0) atTop (𝓝 0) ∨
      ∃ i, Tendsto (T.halfAction w 0) atTop (𝓝 (V.action i)) ∧ ∃ s : ℝ, 0 < s ∧
        Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i z)))
          (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  have hr : ∀ n : ℕ, {z : ℂ | |r| + n < ‖z‖} ⊆ (closedBall 0 r)ᶜ := fun n z hz h0 =>
    (mem_closedBall_zero_iff.1 h0).not_gt (((le_abs_self r).trans (by simp)).trans_lt hz)
  obtain h0 | ⟨i, hi, s, hs, H⟩ := h.exists_tendsto_of_forall (a := 0) (eventually_gt_atTop 0)
    fun η hη => by
      obtain ⟨ε, hε, Λ, hΛ, H⟩ := h.exists_isNearTranslate_of_bound he hC hη
      have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
      obtain ⟨n, hn⟩ := Target.exists_energy_le isClosed_upperHalf.measurableSet hE
        (s := fun n => {z : ℂ | |r| + n < ‖z‖})
        (fun n => isOpen_lt continuous_const continuous_norm)
        (fun m n hmn z hz => (by simpa using hmn : |r| + (m : ℝ) ≤ |r| + n).trans_lt hz) (hr 0)
        (eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
          exact (mem_iInter.1 hz n).not_gt (hn.trans_le (by simp))) hε
      refine ⟨Ioi (Λ * (|r| + n)), Ioi_mem_atTop _, fun t ht t' ht' htt' => ?_⟩
      have ht0 : 0 < t := (by positivity : 0 ≤ Λ * (|r| + n)).trans_lt ht
      have h1 : {z : ℂ | t / Λ < ‖z - (0 : ℝ)‖ ∧ ‖z - (0 : ℝ)‖ < Λ * t'} ⊆
          {z : ℂ | |r| + n < ‖z‖} := fun z hz => by
        have h2 := hz.1
        rw [Complex.ofReal_zero, sub_zero] at h2
        exact ((lt_div_iff₀' hΛ0).2 ht).trans h2
      exact H T hT w 0 t t' ht0 htt' (hw.mono (isOpen_annulus _ _ _) (h1.trans (hr n)))
        ((lintegral_mono_set (inter_subset_inter_left _ h1)).trans hn)
  · exact Or.inl h0
  · simp only [Complex.ofReal_zero, sub_zero] at H
    exact Or.inr ⟨i, hi, s, hs, H.mono_left
      (inf_le_inf_right _ (tendsto_iff_comap.1 tendsto_norm_cobounded_atTop))⟩

end KnotContact.Compactness
