/-
The ends of the limit of a normalised cluster.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ClusterLimit
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Necks

/-!
# Ends of the limit

The limit of a normalised cluster tends to cylinders at the points that keep some mass, at that of a
small end of negative action, and at infinity; the cylinder at infinity has the action of the large
end of the cluster.

## Main results

* `KnotContact.Compactness.HasLimit.exists_end`: the ends at points.
* `KnotContact.Compactness.HasLimit.exists_end_infinity`: the end at infinity.
-/

open Set Filter Topology MeasureTheory Metric Bornology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  [Fintype κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι} {δ : ℝ} {T' : Target} {w : ℂ → Phase} {Z : Finset ℝ} {f : κ → ℝ}

namespace HasLimit

/-- On a neighbourhood of a compact set that misses the points of `Z` the curves are defined. -/
theorem exists_isOpen (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {K : Set ℂ}
    (hK : IsCompact K) (hKZ : K ⊆ offPoints Z) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ D ⊆ offPoints Z ∧ ∀ᶠ n in atTop,
      IsBoundedCurve (T n) L R upperHalf D (u n) ∧
        D ⊆ ball (x n : ℂ) (ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i) := by
  obtain ⟨ε, hε, hKε⟩ := hK.exists_thickening_subset_open (isOpen_offPoints Z) hKZ
  obtain ⟨M, hM⟩ := (hK.isBounded.thickening (δ := ε / 2)).exists_norm_le
  refine ⟨thickening (ε / 2) K, isOpen_thickening, self_subset_thickening (half_pos hε) K,
    (thickening_mono (half_le_self hε.le) K).trans hKε,
    hl.eventually_isBoundedCurve hl.tendsto_centre isOpen_thickening hM (half_pos hε)
      fun z hz i => ?_⟩
  by_contra hcon
  obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 hz
  refine hKε (mem_thickening_iff.2 ⟨y, hy, ?_⟩) (f i) (hl.mem_points i) rfl
  have h1 := dist_triangle_left (f i : ℂ) y z
  rw [dist_eq_norm z] at h1
  linarith

/-- The limit belongs to the setting. -/
theorem mem_limit (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f)
    (h : IsLimitSetting 𝒯 𝒯₀ L R V T) : T' ∈ 𝒯₀ :=
  h.mem_of_tendsto hl.mem_target hl.tendsto_target

theorem sphere_subset_offPoints {a τ : ℝ} (ha : ∀ b ∈ Z, |b - a| ≠ τ) :
    sphere (a : ℂ) τ ⊆ offPoints Z := by
  rintro z hz b hb rfl
  rw [mem_sphere_iff_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz
  exact ha b hb hz

/-- The actions of half circles converge. -/
theorem tendsto_halfAction (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {a τ : ℝ} (hτ : 0 < τ)
    (ha : ∀ b ∈ Z, |b - a| ≠ τ) :
    Tendsto (fun n => (T n).halfAction (u n) a τ) atTop (𝓝 (T'.halfAction w a τ)) := by
  obtain ⟨D, hDo, hD, hDZ, hev⟩ := hl.exists_isOpen (isCompact_sphere _ _)
    (sphere_subset_offPoints ha)
  exact (hl.tendsto.mono hDZ).tendsto_halfAction
    (hl.isBoundedCurve_limit.contDiffOn.mono (inter_subset_inter_left _ hDZ))
    (hl.isBoundedCurve_limit.mapsTo.mono_left (inter_subset_inter_left _ hDZ))
    (hev.mono fun n hn => ⟨hn.1.contDiffOn, hn.1.mapsTo⟩) hDo hl.tendsto_target
    (h.isFamily.contDiffOn_weight _ hl.mem_target)
    (fun n => h.isFamily.contDiffOn_weight _ (hl.mem n)) tendsto_const_nhds tendsto_const_nhds hτ
    fun z _ hz => hD (mem_sphere_iff_norm.2 hz)

/-- A half circle that misses the points of `Z` does not meet the small half circles. -/
theorem eventually_off (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {a τ : ℝ}
    (ha : ∀ b ∈ Z, |b - a| ≠ τ) :
    ∀ᶠ n in atTop, ∀ i, |p n i - a| + r n i < τ ∨ τ + r n i < |p n i - a| := by
  refine eventually_all.2 fun i => ?_
  have h1 := ((hl.tendsto_centre i).sub_const a).abs
  obtain h2 | h2 := (ha _ (hl.mem_points i)).lt_or_gt
  · have h3 := h1.add (hl.small i)
    rw [add_zero] at h3
    exact (h3.eventually_lt_const h2).mono fun n => Or.inl
  · have h3 := h1.sub (hl.small i)
    rw [sub_zero] at h3
    exact (h3.eventually_const_lt h2).mono fun n hn => Or.inr (by linarith)

/-- A small end of negative action stays at zero. -/
theorem eq_zero_of_neg (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {i : κ}
    (hi : V.action (e i) < 0) : f i = 0 :=
  tendsto_nhds_unique (hl.tendsto_centre i)
    (tendsto_const_nhds.congr' (hl.eq_zero.mono fun _ hn => (hn i hi).symm))

/-- The mass of half discs in the limit. -/
theorem tendsto_mass_ball (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {a τ : ℝ} (hτ : 0 < τ)
    (ha : ∀ b ∈ Z, |b - a| ≠ τ) :
    (∀ᶠ n in atTop, clusterMass V T u x ρ p r e n (ball (a : ℂ) τ) ≠ ⊤) ∧
      Tendsto (fun n => (clusterMass V T u x ρ p r e n (ball (a : ℂ) τ)).toReal) atTop
        (𝓝 (T'.halfAction w a τ + inflow V f e a τ)) := by
  obtain ⟨ε, hε, hmass⟩ := hl.exists_mass_error h
  have h0 : ∀ᶠ n in atTop, ∀ i, |p n i - a| < τ ↔ |f i - a| < τ := eventually_all.2 fun i => by
    have h1 := ((hl.tendsto_centre i).sub_const a).abs
    obtain h2 | h2 := (ha _ (hl.mem_points i)).lt_or_gt
    · exact (h1.eventually_lt_const h2).mono fun n hn => iff_of_true hn h2
    · exact (h1.eventually_const_lt h2).mono fun n hn => iff_of_false hn.not_gt h2.not_gt
  have h1 : ∀ᶠ n in atTop, clusterMass V T u x ρ p r e n (ball (a : ℂ) τ) ≠ ⊤ ∧
      |(clusterMass V T u x ρ p r e n (ball (a : ℂ) τ)).toReal -
        ((T n).halfAction (u n) a τ + inflow V f e a τ)| ≤ ε n := by
    filter_upwards [hmass, hl.eventually_off ha, hl.large _ (le_max_left 1 (|a| + τ)), h0]
      with n hn hn1 hn2 hn3
    have h2 := hn a τ hτ (by
      have h2 := abs_sub a (x n)
      nlinarith [le_max_left 1 (|a| + τ), le_max_right 1 (|a| + τ), abs_nonneg (x n)]) hn1
    simpa only [inflow, hn3] using h2
  refine ⟨h1.mono fun n hn => hn.1, ?_⟩
  have h2 : Tendsto (fun n => (clusterMass V T u x ρ p r e n (ball (a : ℂ) τ)).toReal -
      ((T n).halfAction (u n) a τ + inflow V f e a τ)) atTop (𝓝 0) :=
    squeeze_zero_norm' (h1.mono fun n hn => hn.2) hε
  simpa only [sub_add_cancel, zero_add] using
    h2.add ((hl.tendsto_halfAction h hτ ha).add_const (inflow V f e a τ))

section bounds

variable (h : IsLimitSetting 𝒯 𝒯₀ L R V T) (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f)
  {τ : ℝ} (hτ : 0 < τ)
include h hl hτ

/-- Half discs about points of `Z` keep some action, if nothing flows in. -/
theorem le_halfAction_of_mem {a : ℝ} (haZ : a ∈ Z) (ha : ∀ b ∈ Z, |b - a| ≠ τ)
    (hneg : ∀ i, V.action (e i) < 0 → τ ≤ |f i - a|) : δ ≤ T'.halfAction w a τ := by
  obtain ⟨h1, h2⟩ := hl.tendsto_mass_ball h hτ ha
  rw [inflow_eq_zero hneg, add_zero] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [h1, hl.le_mass a haZ (fun i hi hia => hτ.not_ge (by simpa [hia] using hneg i hi))
    τ hτ] with n hn1 hn2
  exact (ENNReal.ofReal_le_iff_le_toReal hn1).1 hn2

/-- No half disc about zero has more action than the large end. -/
theorem halfAction_le_action (ha : ∀ b ∈ Z, |b - 0| ≠ τ) : T'.halfAction w 0 τ ≤ V.action c := by
  obtain ⟨h1, h2⟩ := hl.tendsto_mass_ball h hτ ha
  obtain ⟨h3, h4⟩ := hl.tendsto_mass h
  have h5 := le_of_tendsto_of_tendsto h2 h4
    (h3.mono fun n hn => ENNReal.toReal_mono hn (measure_mono (subset_univ _)))
  rw [inflow_eq fun i hi => by rwa [hl.eq_zero_of_neg hi, sub_zero, abs_zero], totalMass] at h5
  linarith

/-- Half discs of radius at most `1 / 2` about allowed centres have less action than the large
end. -/
theorem halfAction_le_sub {a : ℝ} (ha0 : ∀ i, V.action (e i) < 0 → a = 0)
    (ha : ∀ b ∈ Z, |b - a| ≠ τ) (hτ' : τ ≤ 1 / 2) : T'.halfAction w a τ ≤ V.action c - δ / 2 := by
  refine le_of_tendsto (hl.tendsto_halfAction h hτ ha) ?_
  filter_upwards [hl.halfAction_le a ha0 τ hτ hτ', hl.eventually_off ha] with n hn1 hn2
  exact hn1 hn2

end bounds

/-- The half disc of radius one has almost all of the action. -/
theorem le_halfAction_zero (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {τ : ℝ} (hτ : 1 < τ)
    (ha : ∀ b ∈ Z, |b - 0| ≠ τ) : V.action c - 2 * δ ≤ T'.halfAction w 0 τ :=
  ge_of_tendsto (hl.tendsto_halfAction h (one_pos.trans hτ) ha) (hl.le_halfAction τ hτ)

/-- The limit has finite energy. -/
theorem energy_ne_top (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) :
    T'.energy upperHalf (offPoints Z) w ≠ ⊤ := by
  obtain ⟨h1, h2⟩ := hl.tendsto_mass h
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := totalMass V c e + 1))
    (hl.tendsto.energy_le hl.isBoundedCurve_limit.contDiffOn hl.isBoundedCurve_limit.mapsTo
      (isOpen_offPoints Z) uniqueDiffOn_upperHalf isClosed_upperHalf hl.tendsto_target
      (h.isFamily.contDiffOn_weight _ hl.mem_target)
      (fun n => h.isFamily.contDiffOn_weight _ (hl.mem n)) (fun z hz => ?_) fun K hKZ hK => ?_)
  · obtain ⟨D, hDo, hD, -, hev⟩ := hl.exists_isOpen isCompact_singleton
      (singleton_subset_iff.2 hz.1)
    obtain ⟨q, hq, hqD⟩ := Metric.isOpen_iff.1 hDo z (hD (mem_singleton z))
    exact ⟨q, hq, hev.mono fun n hn => ⟨hn.1.contDiffOn.mono (inter_subset_inter_left _ hqD),
      hn.1.mapsTo.mono_left (inter_subset_inter_left _ hqD)⟩⟩
  · obtain ⟨D, hDo, hD, -, hev⟩ := hl.exists_isOpen hK hKZ
    refine Eventually.frequently ?_
    filter_upwards [hev, h1, h2.eventually_lt_const (lt_add_one _)] with n hn1 hn2 hn3
    refine (energy_le_clusterMass (V := V) (e := e) hK.measurableSet (hD.trans hn1.2)).trans
      ((measure_mono (subset_univ _)).trans ?_)
    rw [← ENNReal.ofReal_toReal hn2]
    exact ENNReal.ofReal_le_ofReal hn3.le

/-- Small half circles about a point of `Z` miss the points of `Z`. -/
theorem eventually_off_points (Z : Finset ℝ) (a : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ b ∈ Z, |b - a| ≠ τ := by
  refine (Filter.eventually_all_finset Z).2 fun b _ => ?_
  obtain hb | hb := (abs_nonneg (b - a)).eq_or_lt
  · filter_upwards [eventually_mem_nhdsWithin] with τ hτ h
    exact (ne_of_gt hτ) (h.symm.trans hb.symm)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with τ hτ h
    exact (ne_of_gt hτ) h

/-- The edges of the limit at a small end of negative action. -/
theorem mem_of_side (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {i : κ} {L₀ L₁ : Set Phase}
    (h₀ : IsLagrangianCone L₀) (h₁ : IsLagrangianCone L₁)
    (hs : ∀ᶠ n in atTop, ∀ a : ℝ, |a - x n| ≤ ρ n → (∀ j, r n j ≤ |a - p n j|) →
      (p n i < a → u n a ∈ L₁) ∧ (a < p n i → u n a ∈ L₀)) {a : ℝ} (ha : (a : ℂ) ∈ offPoints Z) :
    (f i < a → w a ∈ L₁) ∧ (a < f i → w a ∈ L₀) := by
  have haS : (a : ℂ) ∈ upperHalf := by simp [upperHalf]
  have h1 := hl.tendsto.tendstoLocallyUniformlyOn.tendsto_at ⟨ha, haS⟩
  have h2 : ∀ᶠ n in atTop, ∀ j, r n j ≤ |a - p n j| := eventually_all.2 fun j => by
    have h3 := ((hl.tendsto_centre j).const_sub a).abs.sub (hl.small j)
    rw [sub_zero] at h3
    refine (h3.eventually_const_lt (abs_pos.2 (sub_ne_zero.2 fun h4 => ?_))).mono fun n hn => by
      linarith
    exact ha _ (hl.mem_points j) (congrArg _ h4)
  have h3 : ∀ᶠ n in atTop, |a - x n| ≤ ρ n := by
    filter_upwards [hl.large _ (le_max_left 1 |a|)] with n hn
    have h4 := abs_sub a (x n)
    nlinarith [le_max_left 1 |a|, le_max_right 1 |a|, abs_nonneg (x n)]
  have hw := hl.isBoundedCurve_limit.mapsTo ⟨ha, haS⟩
  refine ⟨fun hfa => h₁.mem_of_mem_closure _ (mem_closure_of_tendsto h1 ?_) hw,
    fun hfa => h₀.mem_of_mem_closure _ (mem_closure_of_tendsto h1 ?_) hw⟩
  · filter_upwards [hs, h2, h3, (hl.tendsto_centre i).eventually_lt_const hfa] with n hn hn2 hn3 hn4
    exact (hn a hn3 hn2).1 hn4
  · filter_upwards [hs, h2, h3, (hl.tendsto_centre i).eventually_const_lt hfa] with n hn hn2 hn3 hn4
    exact (hn a hn3 hn2).2 hn4

/-- **The ends at points.**  At a point of `Z` the limit tends to a cylinder.  Its action is
positive if no small end of negative action lies there, and smaller than that of the large end if no
such end lies at another point. -/
theorem exists_end (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) (hs : IsSided V u x ρ p r e) (hδ : 0 < δ)
    {a : ℝ} (ha : a ∈ Z) :
    ∃ i, ((∀ j, V.action (e j) < 0 → f j ≠ a) → 0 < V.action i) ∧
      ((∀ j, V.action (e j) < 0 → f j = a) → V.action i < V.action c) ∧
      Tendsto (T'.halfAction w a) (𝓝[>] 0) (𝓝 (V.action i)) ∧ ∃ s : ℝ, 0 < s ∧
        Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a))))
          (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0) := by
  have hoff := eventually_off_points Z a
  obtain ⟨q, hq, hqZ⟩ : ∃ q > 0, ball (a : ℂ) q \ {(a : ℂ)} ⊆ offPoints Z := by
    obtain ⟨q, hq, h0⟩ := Metric.isOpen_iff.1 (isOpen_offPoints (Z.erase a)) a fun b hb hab =>
      Finset.ne_of_mem_erase hb (Complex.ofReal_injective hab).symm
    refine ⟨q, hq, fun z hz b hb hzb => ?_⟩
    obtain rfl | hba := eq_or_ne b a
    · exact hz.2 hzb
    · exact h0 hz.1 b (Finset.mem_erase.2 ⟨hba, hb⟩) hzb
  have hw := hl.isBoundedCurve_limit.mono (isOpen_ball.sdiff isClosed_singleton) hqZ
  have hE := ne_top_of_le_ne_top (hl.energy_ne_top h)
    (lintegral_mono_set (inter_subset_inter_left _ hqZ))
  have h1 : (∀ j, V.action (e j) < 0 → f j ≠ a) →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), δ ≤ T'.halfAction w a τ := by
    intro hneg
    have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i, V.action (e i) < 0 → τ ≤ |f i - a| :=
      eventually_all.2 fun i => by
        by_cases hi : V.action (e i) < 0
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds
            (abs_pos.2 (sub_ne_zero.2 (hneg i hi))))] with τ hτ _ using hτ
        · exact .of_forall fun τ h0 => (hi h0).elim
    filter_upwards [hoff, eventually_mem_nhdsWithin, h2] with τ hτ hτ0 hτ1
    exact hl.le_halfAction_of_mem h hτ0 ha hτ hτ1
  have h2 : (∀ j, V.action (e j) < 0 → f j = a) →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), T'.halfAction w a τ ≤ V.action c - δ / 2 := by
    intro hneg
    filter_upwards [hoff, eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with τ hτ hτ0 hτ1
    exact hl.halfAction_le_sub h hτ0 (fun i hi => (hneg i hi).symm.trans (hl.eq_zero_of_neg hi))
      hτ hτ1
  obtain ⟨i, h3, h4⟩ : ∃ i, Tendsto (T'.halfAction w a) (𝓝[>] 0) (𝓝 (V.action i)) ∧
      ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a))))
        (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0) := by
    by_cases hneg : ∃ j, V.action (e j) < 0 ∧ f j = a
    · obtain ⟨j, hj, rfl⟩ := hneg
      obtain ⟨L₀, L₁, h₀, h₁, hL, hside⟩ := hs.sides j hj
      refine h.isSetting.exists_end_of_disjoint (hl.mem_limit h) hq hw hE h₀ h₁ hL fun s hsq => ?_
      have key : s ≠ f j → (s : ℂ) ∈ offPoints Z := fun hsf => hqZ ⟨by
        rwa [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real],
          fun h0 => hsf (Complex.ofReal_injective h0)⟩
      exact ⟨fun h0 => (hl.mem_of_side h₀ h₁ hside (key h0.ne')).1 h0,
        fun h0 => (hl.mem_of_side h₀ h₁ hside (key h0.ne)).2 h0⟩
    · push Not at hneg
      exact (h.isSetting.exists_end (hl.mem_limit h) hq hw hE).resolve_left fun h3 =>
        (ge_of_tendsto h3 (h1 hneg)).not_gt hδ
  exact ⟨i, fun hneg => hδ.trans_le (ge_of_tendsto h3 (h1 hneg)),
    fun hneg => by linarith [le_of_tendsto h3 (h2 hneg)], h3, h4⟩

theorem exists_abs_le (Z : Finset ℝ) : ∃ q : ℝ, 0 < q ∧ ∀ b ∈ Z, |b| ≤ q := by
  obtain ⟨q, hq⟩ := Z.finite_toSet.isBounded.exists_norm_le
  exact ⟨max q 1, by positivity, fun b hb => (hq b hb).trans (le_max_left q 1)⟩

/-- **The end at infinity.**  The limit tends to a cylinder with the action of the large end. -/
theorem exists_end_infinity (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) (hδ : IsGap V δ) :
    ∃ i, V.action i = V.action c ∧ Tendsto (T'.halfAction w 0) atTop (𝓝 (V.action c)) ∧
      ∃ s : ℝ, 0 < s ∧ Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i z)))
        (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  obtain ⟨q, hq, hqZ⟩ := exists_abs_le Z
  have hoff : ∀ᶠ τ in atTop, 1 < τ ∧ ∀ b ∈ Z, |b - 0| ≠ τ := by
    filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop q] with τ h1 h2
    exact ⟨h1, fun b hb h3 => by rw [sub_zero] at h3; linarith [hqZ b hb]⟩
  have h1 : ∀ᶠ τ in atTop, V.action c - 2 * δ ≤ T'.halfAction w 0 τ :=
    hoff.mono fun τ hτ => hl.le_halfAction_zero h hτ.1 hτ.2
  have h2 : ∀ᶠ τ in atTop, T'.halfAction w 0 τ ≤ V.action c :=
    hoff.mono fun τ hτ => hl.halfAction_le_action h (one_pos.trans hτ.1) hτ.2
  have hqZ' : (closedBall (0 : ℂ) q)ᶜ ⊆ offPoints Z := by
    rintro z hz b hb rfl
    exact hz (mem_closedBall_zero_iff.2 (by simpa using hqZ b hb))
  obtain h3 | ⟨i, h3, h4⟩ := h.isSetting.exists_end_infinity (hl.mem_limit h)
    (hl.isBoundedCurve_limit.mono isClosed_closedBall.isOpen_compl hqZ')
    (ne_top_of_le_ne_top (hl.energy_ne_top h)
      (lintegral_mono_set (inter_subset_inter_left _ hqZ')))
  · have h4 := hδ.2.1 c
    rw [abs_of_nonneg (le_of_tendsto h3 h2)] at h4
    linarith [ge_of_tendsto h3 h1, hδ.1]
  · have h5 : V.action i = V.action c := by
      by_contra hne
      have h6 := hδ.2.2 _ _ hne
      rw [abs_of_nonpos (sub_nonpos.2 (le_of_tendsto h3 h2))] at h6
      linarith [ge_of_tendsto h3 h1, hδ.1]
    exact ⟨i, h5, h5 ▸ h3, h4⟩

end HasLimit

end KnotContact.Compactness
