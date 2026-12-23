/-
Uniform convergence of normalised clusters up to the large half circle.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitEnds

/-!
# Convergence up to the large half circle

No energy is lost between the limit of a normalised cluster and the large half circle, so there the
curves are near translates of one cylinder, the end of the limit at infinity, and for targets in a
setting near one translate.

## Main results

* `KnotContact.Compactness.HasLimit.exists_infinity`: the large end of the limit.
* `KnotContact.Compactness.HasLimit.eventually_relDist_le_of_isSetting`: uniform convergence, for
  targets in a setting.
-/

open Set Filter Topology MeasureTheory Metric Bornology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  [Fintype κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι} {δ : ℝ} {T' : Target} {w : ℂ → Phase} {Z : Finset ℝ} {f : κ → ℝ}

/-- A triangle inequality for short relative distances. -/
theorem relDist_le_add {a b d : Phase} {η η' : ℝ} (hb : b.2 ≠ 0) (hd : d.2 ≠ 0)
    (h1 : relDist a b ≤ η) (h2 : relDist b d ≤ η') (hη' : η' ≤ 1) : relDist a d ≤ 2 * η + η' := by
  have h3 := mul_le_mul h1 (add_le_add_right (h2.trans hη') 1)
    (add_nonneg zero_le_one (relDist_nonneg b d)) ((relDist_nonneg a b).trans h1)
  linarith [relDist_le hb hd a]

/-- Two covectors near a third one are near each other. -/
theorem relDist_le_five_mul {a b d : Phase} {η : ℝ} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hd : d.2 ≠ 0)
    (hη : η ≤ 1 / 2) (h1 : relDist a b ≤ η) (h2 : relDist a d ≤ η) : relDist b d ≤ 5 * η := by
  linarith [relDist_le_add ha hd (relDist_le_two_mul ha hb (h1.trans hη)) h2 (by linarith)]

/-- The same for two covectors to which a third one is compared. -/
theorem relDist_le_five_mul' {a b d : Phase} {η : ℝ} (ha : a.2 ≠ 0) (hd : d.2 ≠ 0)
    (hη : η ≤ 1 / 2) (h1 : relDist b a ≤ η) (h2 : relDist d a ≤ η) : relDist b d ≤ 5 * η := by
  have h3 := relDist_le_two_mul hd ha (h2.trans hη)
  linarith [relDist_le_add ha hd h1 h3 (by linarith), relDist_nonneg b a]

theorem relDist_scaleFibre_scaleFibre {s t : ℝ} (hs : 0 < s) (a b : Phase) :
    relDist (scaleFibre s a) (scaleFibre t b) = relDist a (scaleFibre (t / s) b) := by
  rw [← relDist_scaleFibre hs a, scaleFibre_scaleFibre, mul_div_cancel₀ _ hs.ne']

namespace HasLimit

/-- On compact sets that miss the points of `Z` the curves converge uniformly. -/
theorem eventually_relDist_le (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {K : Set ℂ}
    (hK : IsCompact K) (hKZ : K ⊆ offPoints Z) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z ∈ K ∩ upperHalf, relDist (u n z) (w z) ≤ η :=
  hl.tendsto.eventually_relDist_le (isOpen_offPoints Z) uniqueDiffOn_upperHalf
    hl.isBoundedCurve_limit.contDiffOn hl.isBoundedCurve_limit.mapsTo
    (hK.inter_right isClosed_upperHalf) (inter_subset_inter_left _ hKZ) hη

/-- Between a fixed half circle and the large one the curves are on short pieces near translates of
one cylinder with the action of the large end. -/
theorem exists_isNearTranslate (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) (hδ : IsGap V δ)
    (hw : Tendsto (T'.halfAction w 0) atTop (𝓝 (V.action c))) {η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    (M : ℝ) : ∃ M₁ ≥ M, ∀ᶠ n in atTop, ∃ j, V.action j = V.action c ∧
      ∀ t ∈ Icc M₁ (2 * ρ n), IsNearTranslate (V.map j) η (u n) 0 (t / 2) (2 * t) := by
  obtain ⟨ε, hε, Λ, hΛ, hneck⟩ := h.exists_isNearTranslate hη
  obtain ⟨q, hq, hqZ⟩ := exists_abs_le Z
  obtain ⟨M₀, hM₀, hM₁, hMq, hMw⟩ := ((eventually_gt_atTop 1).and ((eventually_ge_atTop M).and
    ((eventually_gt_atTop q).and (hw.eventually_const_lt
      (by linarith : V.action c - ε / 4 < V.action c))))).exists
  have hoff : ∀ τ, q < τ → ∀ b ∈ Z, |b - 0| ≠ τ := fun τ hτ b hb h1 => by
    rw [sub_zero] at h1
    linarith [hqZ b hb]
  have hM0 : 0 < M₀ := one_pos.trans hM₀
  have hΛM : M₀ ≤ Λ * M₀ := le_mul_of_one_le_left hM0.le hΛ
  refine ⟨Λ * M₀, hM₁.trans hΛM, ?_⟩
  have hΛM0 : 0 < Λ * M₀ := hM0.trans_le hΛM
  have hoff' := hoff _ (hMq.trans_le hΛM)
  have hupper := (hl.tendsto_halfAction h hΛM0 hoff').eventually_lt_const
    ((hl.halfAction_le_action h hΛM0 hoff').trans_lt (lt_add_of_pos_right _ hδ.1))
  filter_upwards [hneck, hl.isBoundedCurve (4 * Λ) (by linarith),
    hl.large (4 * Λ * M₀) (by linarith),
    hl.abs_lt_one, eventually_all.2 fun i => (hl.small i).eventually_lt_const (sub_pos.2 hM₀),
    (hl.tendsto_halfAction h hM0 (hoff _ hMq)).eventually_const_lt hMw,
    (hl.top_action (3 * Λ) (by positivity)).eventually_lt_const
      (by linarith : V.action c < V.action c + ε / 4),
    hl.le_halfAction _ (hM₀.trans_le hΛM), hupper] with n hneck hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8
  have hρ := hl.radius_pos n
  have hx1 : 4 * (Λ * M₀) * |x n| + 4 * (Λ * M₀) < ρ n := by linarith
  have hx2 : |x n| ≤ 4 * (Λ * M₀) * |x n| :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have hΛρ : ρ n ≤ Λ * ρ n := le_mul_of_one_le_left hρ.le hΛ
  have hsub : {z : ℂ | M₀ < ‖z‖ ∧ ‖z‖ < Λ * (2 * ρ n)} ⊆
      ball (x n : ℂ) (3 * Λ * ρ n) \ closedBall (0 : ℂ) M₀ := fun z hz => by
    have h1 := norm_sub_le z (x n)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    refine ⟨mem_ball_iff_norm.2 ?_, fun h2 => ?_⟩
    · linarith [hz.2]
    · exact hz.1.not_ge (mem_closedBall_zero_iff.1 h2)
  have hdom : ∀ z : ℂ, M₀ ≤ ‖z‖ → ‖z - x n‖ ≤ 3 * Λ * ρ n →
      z ∈ ball (x n : ℂ) (4 * Λ * ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i / (4 * Λ)) := by
    refine fun z hz hz' => ⟨mem_ball_iff_norm.2 (by linarith), fun h1 => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    have h2 := norm_add_le (z - p n i) (p n i)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 := mem_closedBall_iff_norm.1 hi
    have h4 : r n i / (4 * Λ) ≤ r n i := div_le_self (hl.size_pos n i).le (by linarith)
    linarith [hn3 i, hn4 i]
  have hE := (h.isFamily.energy_eq h.isLagrangianCone (hl.mem n) hn1.toIsCurve (κ := Unit)
    (x := x n) (r := 3 * Λ * ρ n) (p := fun _ => 0) (s := fun _ => M₀) (by positivity)
    (fun _ => hM0) (fun _ => by rw [zero_sub, abs_neg]; linarith)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) fun z hz => by
      refine hdom z ?_ (mem_closedBall_iff_norm.1 hz.1.1)
      by_contra h1
      exact hz.1.2 (mem_iUnion.2 ⟨(), by simpa using h1⟩)).2
  simp only [Complex.ofReal_zero, iUnion_const, Finset.univ_unique, Finset.sum_singleton] at hE
  have hset : {z : ℂ | Λ * M₀ / Λ < ‖z - (0 : ℝ)‖ ∧ ‖z - (0 : ℝ)‖ < Λ * (2 * ρ n)} =
      {z : ℂ | M₀ < ‖z‖ ∧ ‖z‖ < Λ * (2 * ρ n)} := by
    rw [mul_div_cancel_left₀ _ (one_pos.trans_le hΛ).ne']
    simp
  have hneck' := hneck (u n) 0 (Λ * M₀) (2 * ρ n) hΛM0
    (by linarith [abs_nonneg (x n)])
  rw [hset] at hneck'
  have hopen : IsOpen {z : ℂ | M₀ < ‖z‖ ∧ ‖z‖ < Λ * (2 * ρ n)} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain h1 | ⟨j, h1⟩ := hneck' (hn1.mono hopen
    fun z hz => hdom z hz.1.le (mem_ball_iff_norm.1 (hsub hz).1).le)
    ((lintegral_mono_set (inter_subset_inter_left _ hsub)).trans
      (hE.trans_le (ENNReal.ofReal_le_ofReal (by linarith))))
  · have h2 := abs_le.1 (h1 _ ⟨le_rfl, by linarith [abs_nonneg (x n)]⟩)
    exact ((hδ.2.1 c).not_ge (abs_le.2 ⟨by linarith [hδ.1], by linarith [hδ.1]⟩)).elim
  · refine ⟨j, ?_, fun t ht => (h1 t ht).1⟩
    have h3 := abs_le.1 (h1 _ ⟨le_rfl, by linarith [abs_nonneg (x n)]⟩).2
    by_contra hne
    have h4 := hδ.2.2 _ _ hne
    exact h4.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Off the half disc of radius `M` the values of the curves are not zero. -/
theorem eventually_snd_ne_zero (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {M : ℝ}
    (hM : 1 < M) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, M ≤ ‖z‖ → ‖z - x n‖ < 2 * ρ n →
      (u n z).2 ≠ 0 := by
  filter_upwards [hl.isBoundedCurve 2 one_le_two, hl.abs_lt_one,
    eventually_all.2 fun i => (hl.small i).eventually_lt_const (sub_pos.2 hM)]
    with n hn1 hn2 hn3 z hz hz1 hz2
  refine hn1.mapsTo ⟨⟨mem_ball_iff_norm.2 hz2, fun h1 => ?_⟩, hz⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  have h2 := norm_add_le (z - p n i) (p n i)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2
  linarith [hn2 i, hn3 i, mem_closedBall_iff_norm.1 hi, hl.size_pos n i]

/-- **The cylinder at infinity** is that of the large end, and between a fixed half circle and the
large one the curves are near translates of it on short pieces. -/
theorem eq_and_eventually_isNearTranslate (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) (hδ : IsGap V δ)
    (hw : Tendsto (T'.halfAction w 0) atTop (𝓝 (V.action c))) {i : ι}
    (hi : V.action i = V.action c) {s : ℝ} (hs : 0 < s)
    (hwi : Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) {η : ℝ} (hη : 0 < η) (M₀ : ℝ) :
    i = c ∧ ∃ M ≥ M₀, ∀ᶠ n in atTop, ∀ t ∈ Icc M (2 * ρ n),
      IsNearTranslate (V.map c) η (u n) 0 (t / 2) (2 * t) := by
  obtain ⟨η₀, hη₀, heq⟩ := h.isSetting.exists_eq_of_near
  obtain ⟨η₁, hη₁, h1δ, h1η₀, h1η, h1⟩ : ∃ η₁ > 0, η₁ ≤ δ ∧ 15 * η₁ ≤ η₀ ∧ η₁ ≤ η ∧
      η₁ ≤ 1 / 100 := by
    refine ⟨min (min δ (η₀ / 15)) (min η (1 / 100)), ?_, ?_, ?_, ?_, ?_⟩
    · have := hδ.1
      positivity
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · linarith [(min_le_left (min δ (η₀ / 15)) (min η (1 / 100))).trans (min_le_right _ _)]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨q, hq, hqZ⟩ := exists_abs_le Z
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ upperHalf, M ≤ ‖z‖ →
      relDist (w z) (scaleFibre s (V.map i z)) ≤ η₁ := by
    obtain ⟨M, -, hM⟩ := hasBasis_cobounded_norm.eventually_iff.1
      (eventually_inf_principal.1 (hwi.eventually_le_const hη₁))
    exact ⟨M, fun z hz hz' => hM hz' hz⟩
  obtain ⟨M₁, hM₁, hnear⟩ := hl.exists_isNearTranslate h hδ hw hη₁ h1δ
    (max (max M M₀) (max 2 (q + 1)))
  have hM₂ : 2 ≤ M₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM₁
  have hMq : q + 1 ≤ M₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM₁
  have hMM : M ≤ M₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hM₁
  have hMM₀ : M₀ ≤ M₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hM₁
  set K : Set ℂ := closedBall 0 (2 * M₁) \ ball 0 M₁
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hKZ : K ⊆ offPoints Z := by
    rintro z hz b hb rfl
    refine hz.2 (mem_ball_zero_iff.2 ?_)
    rw [Complex.norm_real]
    exact (hqZ b hb).trans_lt (by linarith)
  have hev : ∀ᶠ n in atTop, i = c ∧ ∀ t ∈ Icc M₁ (2 * ρ n),
      IsNearTranslate (V.map c) η (u n) 0 (t / 2) (2 * t) := by
    filter_upwards [hnear, hl.eventually_relDist_le hK hKZ hη₁,
      hl.eventually_snd_ne_zero (by linarith : 1 < M₁), hl.top 4 (by norm_num) η₁ hη₁,
      hl.large (4 * M₁) (by linarith), hl.large 8 (by norm_num),
      hl.large _ (le_max_right (2 / η₀) 1)]
      with n ⟨j, hj, hjs⟩ hn2 hn3 ⟨s₂, hs₂, hcs⟩ hn5 hn6 hn7
    have hρ := hl.radius_pos n
    have hx0 := abs_nonneg (x n)
    have hxM : 4 * M₁ < ρ n :=
      (le_mul_of_one_le_right (by linarith) (by linarith)).trans_lt hn5
    have hx8 : 8 * |x n| < ρ n := by linarith
    have hxη : |x n| ≤ η₀ * (ρ n / 2) := by
      have h2 := (mul_le_mul (le_max_left (2 / η₀) 1) (le_add_of_nonneg_right zero_le_one) hx0
        (by positivity)).trans hn7.le
      rw [div_mul_eq_mul_div, div_le_iff₀ hη₀] at h2
      linarith
    have hzx : ∀ z : ℂ, |‖z - x n‖ - ‖z‖| ≤ |x n| := fun z => by
      have h2 := abs_norm_sub_norm_le (z - x n) z
      rwa [sub_sub_cancel_left, norm_neg, Complex.norm_real] at h2
    have hz0 : ∀ z : ℂ, M₁ ≤ ‖z‖ → z ≠ 0 := fun z hz => norm_pos_iff.1 (by linarith)
    have hne : ∀ (k : ι) (z : ℂ) {t : ℝ}, 0 < t → z ∈ upperHalf → z ≠ 0 →
        (scaleFibre t (V.map k z)).2 ≠ 0 := fun k z t ht hz hz0 =>
      smul_ne_zero ht.ne' (h.isSetting.map_snd_ne_zero k hz hz0)
    obtain ⟨s₀, hs₀, hjs₀⟩ := hjs (ρ n / 2) ⟨by linarith, by linarith⟩
    obtain ⟨s₁, hs₁, hjs₁⟩ := hjs M₁ ⟨le_rfl, by linarith⟩
    simp only [Complex.ofReal_zero, sub_zero] at hjs₀ hjs₁
    have hjc : j = c := by
      refine heq j c hj (s₂ / s₀) (x n) (ρ n / 2) (by positivity) (by positivity) hxη
        fun z hz hz1 hz2 => ?_
      have h2 := abs_le.1 (hzx z)
      have h3 : z - x n ∈ upperHalf := by simpa [upperHalf] using hz
      rw [← relDist_scaleFibre_scaleFibre hs₀]
      refine (relDist_le_five_mul (hn3 z hz (by linarith) (by linarith))
        (hne j z hs₀ hz (hz0 z (by linarith)))
        (hne c _ hs₂ h3 (norm_pos_iff.1 (by linarith))) (by linarith) (hjs₀ z hz (by linarith)
          hz2) (hcs z hz (by linarith) (by linarith))).trans (by linarith)
    have hij : j = i := by
      refine heq j i (hj.trans hi.symm) (s / s₁) 0 M₁ (by positivity) (by linarith)
        (by rw [abs_zero]; positivity) fun z hz hz1 hz2 => ?_
      have h2 := abs_le.1 (hzx z)
      have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.2 hz2, fun h3 =>
        (mem_ball_zero_iff.1 h3).not_ge hz1⟩
      have hU := hn3 z hz hz1 (by linarith)
      have h3 := relDist_le_add (hl.isBoundedCurve_limit.mapsTo ⟨hKZ hzK, hz⟩)
        (hne i z hs hz (hz0 z hz1)) (hn2 z ⟨hzK, hz⟩) (hM z hz (hMM.trans hz1)) (by linarith)
      rw [Complex.ofReal_zero, sub_zero, ← relDist_scaleFibre_scaleFibre hs₁]
      exact (relDist_le_five_mul (η := 3 * η₁) hU (hne j z hs₁ hz (hz0 z hz1))
        (hne i z hs hz (hz0 z hz1)) (by linarith) ((hjs₁ z hz (by linarith) hz2).trans
          (by linarith)) (h3.trans (by linarith))).trans (by linarith)
    subst hjc
    exact ⟨hij.symm, fun t ht => (hjs t ht).mono h1η le_rfl le_rfl⟩
  exact ⟨hev.exists.choose_spec.1, M₁, hMM₀, hev.mono fun n hn => hn.2⟩

/-- **Convergence up to the large half circle**, for targets in a setting: there the curves are near
one translate of the cylinder. -/
theorem eventually_relDist_le_of_le (h : IsSetting 𝒯 L R V)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) (hδ : IsGap V δ)
    (hw : Tendsto (T'.halfAction w 0) atTop (𝓝 (V.action c))) {s : ℝ} (hs : 0 < s)
    (hwc : Tendsto (fun z => relDist (w z) (scaleFibre s (V.map c z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ M, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, M ≤ ‖z‖ → ‖z - x n‖ ≤ ρ n →
      relDist (u n z) (w z) ≤ η := by
  obtain ⟨η₁, hη₁, h1η, h1⟩ : ∃ η₁ > 0, 85 * η₁ ≤ η ∧ η₁ ≤ 1 / 100 :=
    ⟨min (η / 85) (1 / 100), by positivity, by linarith [min_le_left (η / 85) (1 / 100)],
      min_le_right _ _⟩
  obtain ⟨η₂, hη₂, hstiff⟩ := h.stiff c η₁ hη₁
  obtain ⟨q, hq, hqZ⟩ := exists_abs_le Z
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ upperHalf, M ≤ ‖z‖ →
      relDist (w z) (scaleFibre s (V.map c z)) ≤ η₁ := by
    obtain ⟨M, -, hM⟩ := hasBasis_cobounded_norm.eventually_iff.1
      (eventually_inf_principal.1 (hwc.eventually_le_const hη₁))
    exact ⟨M, fun z hz hz' => hM hz' hz⟩
  obtain ⟨-, M₁, hM₁, hnear⟩ := hl.eq_and_eventually_isNearTranslate (h.isLimitSetting hl.mem) hδ hw
    rfl hs hwc hη₂ (max M (max 4 (q + 1)))
  have hM₂ : 4 ≤ M₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM₁
  have hMq : q + 1 ≤ M₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM₁
  have hMM : M ≤ M₁ := (le_max_left _ _).trans hM₁
  have hIm : (M₁ * Complex.I : ℂ) ∈ upperHalf := by
    simpa [upperHalf] using zero_le_four.trans hM₂
  have hIn : ‖(M₁ * Complex.I : ℂ)‖ = M₁ := by
    simp [abs_of_nonneg (zero_le_four.trans hM₂)]
  have hI : (M₁ * Complex.I : ℂ) ∈ offPoints Z := fun b hb h2 => by
    have h3 := hqZ b hb
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at hIn
    linarith
  refine ⟨M₁, ?_⟩
  filter_upwards [hnear, hl.eventually_relDist_le isCompact_singleton (singleton_subset_iff.2 hI)
    hη₁, hl.eventually_snd_ne_zero (by linarith : 1 < M₁), hl.isBoundedCurve 5 (by norm_num),
    hl.abs_lt_one, eventually_all.2 fun i => (hl.small i).eventually_lt_const one_pos,
    hl.large M₁ (by linarith)] with n hn1 hn2 hn3 hn4 hn5 hn6 hn7 z hz hz1 hz2
  have hρ := hl.radius_pos n
  have hx0 := abs_nonneg (x n)
  have hxM : M₁ * |x n| + M₁ < ρ n := by linarith
  have hxρ : |x n| < ρ n := by nlinarith
  obtain ⟨s₁, hs₁, hcs⟩ := hstiff (T n) (hl.mem n) (u n) 0 M₁ (2 * ρ n) (by linarith)
    (by nlinarith) (hn4.mono (isOpen_annulus _ _ _) fun z hz => by
      rw [mem_ofPred_eq, Complex.ofReal_zero, sub_zero] at hz
      refine ⟨mem_ball_iff_norm.2 ?_, fun h2 => ?_⟩
      · have h2 := norm_sub_le z (x n)
        rw [Complex.norm_real, Real.norm_eq_abs] at h2
        linarith [hz.2]
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        have h3 := norm_add_le (z - p n i) (p n i)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h3
        linarith [hn5 i, hn6 i, mem_closedBall_iff_norm.1 hi, hl.size_pos n i, hz.1])
    fun t ht ht' => (hn1 t ⟨ht, by linarith⟩).mono le_rfl (by linarith) le_rfl
  simp only [Complex.ofReal_zero, sub_zero] at hcs
  have hz0 : ∀ z : ℂ, M₁ ≤ ‖z‖ → z ≠ 0 := fun z hz => norm_pos_iff.1 (by linarith)
  have hne : ∀ (z : ℂ) {t : ℝ}, 0 < t → z ∈ upperHalf → M₁ ≤ ‖z‖ →
      (scaleFibre t (V.map c z)).2 ≠ 0 := fun z t ht hz hz' =>
    smul_ne_zero ht.ne' (h.map_snd_ne_zero c hz (hz0 z hz'))
  have hzx : ∀ z : ℂ, |‖z - x n‖ - ‖z‖| ≤ |x n| := fun z => by
    have h2 := abs_norm_sub_norm_le (z - x n) z
    rwa [sub_sub_cancel_left, norm_neg, Complex.norm_real] at h2
  have hss : |s₁ / s - 1| ≤ 15 * η₁ := by
    have h2 := abs_le.1 (hzx (M₁ * Complex.I))
    rw [← relDist_scaleFibre_self (h.map_snd_ne_zero c hIm (hz0 _ hIn.ge)) s₁ hs]
    have h3 := relDist_le_add (hl.isBoundedCurve_limit.mapsTo ⟨hI, hIm⟩) (hne _ hs hIm hIn.ge)
      (hn2 _ ⟨rfl, hIm⟩) (hM _ hIm (hMM.trans hIn.ge)) (by linarith)
    exact (relDist_le_five_mul (η := 3 * η₁) (hn3 _ hIm hIn.ge (by nlinarith))
      (hne _ hs₁ hIm hIn.ge) (hne _ hs hIm hIn.ge) (by linarith)
      ((hcs _ hIm hIn.ge (by nlinarith)).trans (by linarith)) (h3.trans (by linarith))).trans
        (by linarith)
  have h2 := abs_le.1 (hzx z)
  rw [← relDist_scaleFibre_self (h.map_snd_ne_zero c hz (hz0 z hz1)) s₁ hs] at hss
  have h3 := relDist_le_add (hne z hs₁ hz hz1) (hne z hs hz hz1)
    (hcs z hz hz1 (by linarith)) hss (by linarith)
  have hzZ : z ∈ offPoints Z := by
    rintro b hb rfl
    rw [Complex.norm_real] at hz1
    linarith [hqZ b hb, Real.norm_eq_abs b]
  exact (relDist_le_five_mul' (η := 17 * η₁) (hne z hs hz hz1)
    (hl.isBoundedCurve_limit.mapsTo ⟨hzZ, hz⟩) (by linarith) (h3.trans (by linarith))
      ((hM z hz (hMM.trans hz1)).trans (by linarith))).trans (by linarith)

/-- **The large end of the limit** is the large end of the cluster. -/
theorem exists_infinity (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) (hδ : IsGap V δ) :
    Tendsto (T'.halfAction w 0) atTop (𝓝 (V.action c)) ∧
      ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (w z) (scaleFibre s (V.map c z)))
        (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  obtain ⟨i, hi, hw, s, hs, hwi⟩ := hl.exists_end_infinity h hδ
  obtain ⟨rfl, -⟩ := hl.eq_and_eventually_isNearTranslate h hδ hw hi hs hwi one_pos 0
  exact ⟨hw, s, hs, hwi⟩

/-- For targets in a setting the curves converge uniformly up to the large half circle, off fixed
half discs about the points of `Z`. -/
theorem eventually_relDist_le_of_isSetting (h : IsSetting 𝒯 L R V)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) (hδ : IsGap V δ) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, ‖z - x n‖ ≤ ρ n →
      (∀ a ∈ Z, τ ≤ ‖z - a‖) → relDist (u n z) (w z) ≤ η := by
  obtain ⟨hw, s, hs, hwc⟩ := hl.exists_infinity (h.isLimitSetting hl.mem) hδ
  obtain ⟨M, hM⟩ := hl.eventually_relDist_le_of_le h hδ hw hs hwc hη
  have hK : IsCompact (closedBall (0 : ℂ) M \ ⋃ a ∈ Z, ball (a : ℂ) τ) :=
    (isCompact_closedBall _ _).diff (isOpen_biUnion fun _ _ => isOpen_ball)
  filter_upwards [hM, hl.eventually_relDist_le hK (fun z hz a ha hza => hz.2 (mem_iUnion₂.2
    ⟨a, ha, by rw [hza]; exact mem_ball_self hτ⟩)) hη] with n hn1 hn2 z hz hzx hza
  obtain h1 | h1 := le_total M ‖z‖
  · exact hn1 z hz h1 hzx
  · refine hn2 z ⟨⟨mem_closedBall_zero_iff.2 h1, fun h2 => ?_⟩, hz⟩
    obtain ⟨a, ha, h3⟩ := mem_iUnion₂.1 h2
    exact (mem_ball_iff_norm.1 h3).not_ge (hza a ha)

end HasLimit

end KnotContact.Compactness
