/-
Half discs of a cluster that carry almost all of its mass.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ClusterMass
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Clusters
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Concentration

/-!
# Normalised clusters

In a cluster that has energy, and at most one small end of negative action, there are half discs
about this end that carry almost all of the mass, while those of half their radius do not; without
such an end their centres are arbitrary.  The large half circle is large compared with them, and the
small ones are small half circles inside them.  In affine coordinates in which these half discs have
radius one and centre zero the cluster is normalised.

## Main definitions

* `KnotContact.Compactness.IsGap`: numbers that are small compared with differences of actions.
* `KnotContact.Compactness.IsHeavy`: the half discs.
* `KnotContact.Compactness.IsNormalised`: normalised clusters.

## Main results

* `KnotContact.Compactness.IsSetting.exists_gap`: actions are separated.
* `KnotContact.Compactness.IsCluster.exists_isHeavy`: heavy half discs exist.
* `KnotContact.Compactness.IsCluster.exists_isNormalised`: normalised coordinates exist.
-/

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  [Fintype κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι} {δ : ℝ} {y σ : ℕ → ℝ}

/-- The number `δ` is small compared with all actions and their differences. -/
def IsGap (V : Cylinders ι) (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ i, 4 * δ < |V.action i|) ∧
    ∀ i j, V.action i ≠ V.action j → 4 * δ < |V.action i - V.action j|

/-- The half disc of radius `σ` about the point `y` of `A` has the mass `m`, but none of half its
radius about a point of `A` does. -/
structure IsHeavy (μ : Measure ℂ) (A : Set ℝ) (m y σ : ℝ) : Prop where
  pos : 0 < σ
  mem : y ∈ A
  le_mass : ENNReal.ofReal m ≤ μ (ball (y : ℂ) σ)
  mass_lt : ∀ a ∈ A, ∀ τ ≤ σ / 2, μ (ball (a : ℂ) τ) < ENNReal.ofReal m

/-- The points at which all small ends of negative action lie. -/
def centres (V : Cylinders ι) (q : κ → ℝ) (e : κ → ι) : Set ℝ :=
  {b | ∀ i, V.action (e i) < 0 → q i = b}

/-- Actions are separated. -/
theorem IsSetting.exists_gap (h : IsSetting 𝒯 L R V) : ∃ δ, IsGap V δ := by
  have := h.finite
  have key : ∀ a : ℝ, a ≠ 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 4 * δ < |a| := fun a ha => by
    have h1 : Tendsto (fun δ : ℝ => 4 * δ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul (4 : ℝ)).tendsto 0
    exact (h1.mono_left nhdsWithin_le_nhds).eventually_lt_const (abs_pos.2 ha)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, V.action i ≠ V.action j →
      4 * δ < |V.action i - V.action j| := eventually_all.2 fun i => eventually_all.2 fun j => by
    by_cases hij : V.action i = V.action j
    · exact .of_forall fun δ h => (h hij).elim
    · exact (key _ (sub_ne_zero.2 hij)).mono fun δ hδ _ => hδ
  obtain ⟨δ, h0, h1, h2⟩ := (eventually_mem_nhdsWithin.and ((eventually_all.2 fun i =>
    key _ (h.action_ne_zero i)).and h2)).exists
  exact ⟨δ, h0, h1, h2⟩

theorem add_le_toReal_of_disjoint {μ : Measure ℂ} (hμ : μ univ ≠ ⊤) {s t : Set ℂ}
    (ht : MeasurableSet t) (hst : Disjoint s t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ENNReal.ofReal a ≤ μ s) (ht' : ENNReal.ofReal b ≤ μ t) : a + b ≤ (μ univ).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal hμ, ENNReal.ofReal_add ha hb]
  exact (add_le_add hs ht').trans ((measure_union hst ht).symm.trans_le
    (measure_mono (subset_univ _)))

omit [Fintype κ] in
theorem isClosed_centres (q : κ → ℝ) : IsClosed (centres V q e) := by
  simp only [centres, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq continuous_const continuous_id

theorem action_le_totalMass : V.action c ≤ totalMass V c e :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => negPart_nonneg _)

namespace IsCluster

section energy

variable (h : IsLimitSetting 𝒯 𝒯₀ L R V T) (hc : IsCluster 𝒯 L R V T u x ρ c p r e)
  (hi : ∀ i, (∀ j, V.action (e j) < 0 → j = i) → V.action (e i) ≠ V.action c) (hδ : IsGap V δ)
include h hc hi hδ

/-- If all other small ends have positive action, that of the remaining one is smaller than that of
the large end. -/
theorem action_lt {i : κ} (hone : ∀ j, V.action (e j) < 0 → j = i) :
    V.action (e i) < V.action c - 4 * δ := by
  classical
  have h1 := (hc.tendsto_energy h le_rfl).2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
  have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase i, V.action (e j) := Finset.sum_nonneg fun j hj =>
    not_lt.1 fun h0 => Finset.ne_of_mem_erase hj (hone j h0)
  have h3 := hδ.2.2 _ _ (hi i hone)
  rw [abs_of_nonpos (by linarith)] at h3
  linarith

/-- A cluster that has energy has mass. -/
theorem lt_totalMass (hone : {i | V.action (e i) < 0}.Subsingleton) :
    4 * δ < totalMass V c e := by
  by_cases h0 : ∃ i, V.action (e i) < 0
  · obtain ⟨i, h0⟩ := h0
    have h1 := hc.action_lt h hi hδ fun j hj => hone hj h0
    have h2 : (V.action (e i))⁻ ≤ ∑ i, (V.action (e i))⁻ := Finset.single_le_sum
      (f := fun i => (V.action (e i))⁻) (fun _ _ => negPart_nonneg _) (Finset.mem_univ i)
    rw [totalMass]
    linarith [neg_le_negPart (V.action (e i))]
  · push Not at h0
    have h1 := (Finset.sum_nonneg fun i _ => h0 i).trans (hc.tendsto_energy h le_rfl).2
    have h2 := hδ.2.1 c
    rw [abs_of_nonneg h1] at h2
    exact h2.trans_le action_le_totalMass

end energy

/-- There are allowed centres near that of the large half circle. -/
theorem exists_mem_centres (hc : IsCluster 𝒯 L R V T u x ρ c p r e)
    (hone : {i | V.action (e i) < 0}.Subsingleton) : ∃ b : ℕ → ℝ, (∀ n, b n ∈ centres V (p n) e) ∧
      ∀ Λ ≥ 0, ∀ᶠ n in atTop, Λ * |b n - x n| ≤ ρ n := by
  by_cases h0 : ∃ i, V.action (e i) < 0
  · obtain ⟨i, h0⟩ := h0
    exact ⟨fun n => p n i, fun n j hj => congrArg (p n) (hone hj h0), fun Λ hΛ =>
      (hc.inside i Λ).mono fun n hn => (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hc.size_pos n i).le) hΛ).trans hn⟩
  · exact ⟨x, fun n i hi => (h0 ⟨i, hi⟩).elim, fun Λ _ => .of_forall fun n => by
      simpa using (hc.radius_pos n).le⟩

/-- Heavy half discs exist. -/
theorem exists_isHeavy (h : IsLimitSetting 𝒯 𝒯₀ L R V T) (hc : IsCluster 𝒯 L R V T u x ρ c p r e)
    (hone : {i | V.action (e i) < 0}.Subsingleton)
    (hi : ∀ i, (∀ j, V.action (e j) < 0 → j = i) → V.action (e i) ≠ V.action c) (hδ : IsGap V δ) :
    ∃ y σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧ ∀ᶠ n in atTop, IsHeavy (clusterMass V T u x ρ p r e n)
      (centres V (p n) e) (totalMass V c e - δ) (y n) (σ n) := by
  obtain ⟨h1, h2⟩ := hc.tendsto_mass h
  obtain ⟨b, hb, hbx⟩ := hc.exists_mem_centres hone
  have hA : 0 < totalMass V c e - δ := by linarith [hδ.1, hc.lt_totalMass h hi hδ hone]
  have key : ∀ᶠ n in atTop, ∃ y σ : ℝ, IsHeavy (clusterMass V T u x ρ p r e n)
      (centres V (p n) e) (totalMass V c e - δ) y σ := by
    filter_upwards [h1, h2.eventually_const_lt (sub_lt_self _ hδ.1), hc.eventually_inside 1,
      hc.eventually_apart 0, hbx 1 zero_le_one] with n hn1 hn2 hn3 hn4 hn5
    have : IsFiniteMeasure (clusterMass V T u x ρ p r e n) := ⟨hn1.lt_top⟩
    have hp : Function.Injective (p n) := fun i j hij => by
      by_contra hne
      simpa [hij] using hn4 i j hne
    have h3 : ∀ a ∈ centres V (p n) e, clusterMass V T u x ρ p r e n {(a : ℂ)} <
        ENNReal.ofReal (totalMass V c e - δ) := fun a ha =>
      clusterMass_singleton_lt hp hA fun i hia => by
        have h3 := hc.action_lt h hi hδ fun j hj =>
          hp ((ha j hj).trans (Complex.ofReal_injective hia).symm)
        linarith [action_le_totalMass (V := V) (c := c) (e := e), hδ.1]
    have h4 : ball (x n : ℂ) (ρ n) ⊆ ball (b n : ℂ) (2 * ρ n) := by
      refine ball_subset_ball' ?_
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      linarith
    have h5 := (ENNReal.ofReal_le_iff_le_toReal hn1).2 hn2.le
    rw [clusterMass_univ fun i => by linarith [hn3 i, hc.size_pos n i]] at h5
    obtain ⟨y, hy, σ, hσ, h6, h7⟩ := exists_ball_forall_half_lt (ENNReal.ofReal_pos.2 hA).ne'
      (isClosed_centres _) h3 (hb n) (h5.trans (measure_mono h4))
    exact ⟨y, σ, hσ, hy, h6, h7⟩
  obtain ⟨y, hy⟩ := key.choice
  obtain ⟨σ, hσ⟩ := hy.choice
  refine ⟨y, fun n => if 0 < σ n then σ n else 1, fun n => ?_, hσ.mono fun n hn => ?_⟩
  · dsimp only
    split_ifs with h3
    exacts [h3, one_pos]
  · simpa only [if_pos hn.pos] using hn

section heavy

variable (h : IsLimitSetting 𝒯 𝒯₀ L R V T) (hc : IsCluster 𝒯 L R V T u x ρ c p r e)
  (hone : {i | V.action (e i) < 0}.Subsingleton)
  (hi : ∀ i, (∀ j, V.action (e j) < 0 → j = i) → V.action (e i) ≠ V.action c) (hδ : IsGap V δ)
  (hy : ∀ᶠ n in atTop, IsHeavy (clusterMass V T u x ρ p r e n) (centres V (p n) e)
    (totalMass V c e - δ) (y n) (σ n))
include h hc hone hi hδ hy

/-- Heavy half discs are small compared with the large half circle. -/
theorem eventually_heavy_inside {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ᶠ n in atTop, Λ * (|y n - x n| + σ n) < ρ n := by
  obtain ⟨ε, hε, hmass⟩ := hc.exists_mass_error h
  obtain ⟨h1, h2⟩ := hc.tendsto_mass h
  obtain ⟨b, hb, hbx⟩ := hc.exists_mem_centres hone
  have hA := hc.lt_totalMass h hi hδ hone
  have h3 := (hc.top_action (10 * Λ)⁻¹ (by positivity)).sub hε
  rw [sub_zero] at h3
  filter_upwards [hy, hmass, h1, h2.eventually_lt_const (lt_add_of_pos_right _ hδ.1),
    h3.eventually_const_lt (sub_lt_self _ hδ.1), hc.eventually_inside (10 * Λ),
    hbx (10 * Λ) (by positivity)] with n hn1 hn2 hn3 hn4 hn5 hn6 hn7
  set q := (10 * Λ)⁻¹ * ρ n with hq
  have hq0 : 0 < q := mul_pos (by positivity) (hc.radius_pos n)
  have hqρ : 10 * Λ * q = ρ n := by rw [hq]; field_simp
  rw [← hqρ] at hn7
  have hbq : |b n - x n| ≤ q := le_of_mul_le_mul_left hn7 (by positivity)
  have hpq : ∀ i, |p n i - x n| + r n i < q := fun i => by
    have := hn6 i
    rw [← hqρ] at this
    exact lt_of_mul_lt_mul_left this (by positivity)
  obtain ⟨h4, h5⟩ := hn2 (x n) q hq0 (by simp; nlinarith) fun i => Or.inl (hpq i)
  rw [inflow_eq fun i _ => by linarith [hpq i, hc.size_pos n i]] at h5
  have h6 : ENNReal.ofReal (totalMass V c e - δ) ≤
      clusterMass V T u x ρ p r e n (ball (x n : ℂ) q) := by
    rw [ENNReal.ofReal_le_iff_le_toReal h4, totalMass]
    linarith [(abs_le.1 h5).1]
  have h7 : σ n < 4 * q := by
    by_contra hcon
    refine (hn1.mass_lt (b n) (hb n) (2 * q) (by linarith)).not_ge
      (h6.trans (measure_mono (ball_subset_ball' ?_)))
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    linarith
  have h8 : |y n - x n| < σ n + q := by
    by_contra hcon
    have h9 := add_le_toReal_of_disjoint hn3 measurableSet_ball
      (ball_disjoint_ball (x := (y n : ℂ)) (y := x n) (δ := σ n) (ε := q) (by
        rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
        exact not_lt.1 hcon)) (by linarith [hδ.1]) (by linarith [hδ.1]) hn1.le_mass h6
    linarith [hδ.1]
  calc Λ * (|y n - x n| + σ n) < Λ * (10 * q) := by gcongr; linarith
    _ = ρ n := by rw [← hqρ]; ring

/-- The small ends lie in heavy half discs. -/
theorem eventually_mem_heavy : ∀ᶠ n in atTop, ∀ i, |p n i - y n| < σ n := by
  obtain ⟨h1, h2⟩ := hc.tendsto_mass h
  have hA := hc.lt_totalMass h hi hδ hone
  filter_upwards [hy, h1, h2.eventually_lt_const (lt_add_of_pos_right _ hδ.1)] with n hn1 hn2 hn3 i
  obtain hi0 | hi0 := lt_or_ge (V.action (e i)) 0
  · rw [hn1.mem i hi0, sub_self, abs_zero]
    exact hn1.pos
  by_contra hcon
  have h3 : (p n i : ℂ) ∉ ball (y n : ℂ) (σ n) := by
    rwa [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h3 := add_le_toReal_of_disjoint hn2 (measurableSet_singleton _)
    (disjoint_singleton_right.2 h3) (by linarith [hδ.1]) hi0 hn1.le_mass
    (ofReal_action_le_clusterMass (measurableSet_singleton _) (mem_singleton _))
  have h4 := hδ.2.1 (e i)
  rw [abs_of_nonneg hi0] at h4
  linarith [hδ.1]

/-- The small half circles are small compared with heavy half discs. -/
theorem eventually_heavy_small {Λ : ℝ} (hΛ : 1 ≤ Λ) : ∀ᶠ n in atTop, ∀ i, Λ * r n i < σ n := by
  obtain ⟨ε, hε, hmass⟩ := hc.exists_mass_error h
  refine eventually_all.2 fun i => ?_
  by_cases h0 : ∀ j, V.action (e j) < 0 → j = i
  · have h3 := (hc.ends_action i (2 * Λ) (by positivity)).add hε
    rw [add_zero] at h3
    filter_upwards [hy, hmass, hc.eventually_mem_heavy h hone hi hδ hy,
      h3.eventually_lt_const (by linarith [hc.action_lt h hi hδ h0, hδ.1] :
        V.action (e i) < V.action c - δ), hc.eventually_inside (2 * Λ),
      hc.eventually_apart (2 * Λ)] with n hn1 hn2 hn3 hn4 hn5 hn6
    by_contra hcon
    have hr := hc.size_pos n i
    obtain ⟨h4, h5⟩ := hn2 (p n i) (2 * Λ * r n i) (by positivity)
      (by nlinarith [hn5 i, abs_nonneg (p n i - x n)]) fun j => by
        by_cases hij : j = i
        · left
          rw [hij, sub_self, abs_zero]
          nlinarith
        · right
          nlinarith [hn6 j i hij, hc.size_pos n j]
    rw [inflow_eq fun j hj => by rw [h0 j hj, sub_self, abs_zero]; positivity] at h5
    have h6 : ball (y n : ℂ) (σ n) ⊆ ball (p n i : ℂ) (2 * Λ * r n i) := by
      refine ball_subset_ball' ?_
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      linarith [hn3 i]
    have h7 := hn1.le_mass.trans (measure_mono h6)
    rw [ENNReal.ofReal_le_iff_le_toReal h4, totalMass] at h7
    linarith [(abs_le.1 h5).2]
  · push Not at h0
    obtain ⟨j, hj, hji⟩ := h0
    filter_upwards [hy, hc.eventually_mem_heavy h hone hi hδ hy, hc.eventually_apart Λ]
      with n hn1 hn2 hn3
    have h1 := hn2 i
    rw [← hn1.mem j hj] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := r n i)
      (hc.size_pos n j).le) (zero_le_one.trans hΛ)
    exact h2.trans_lt ((hn3 i j hji.symm).trans h1)

/-- The action of half circles about heavy half discs. -/
theorem eventually_le_halfAction {τ : ℝ} (hτ : 1 < τ) :
    ∀ᶠ n in atTop, V.action c - 2 * δ ≤ (T n).halfAction (u n) (y n) (τ * σ n) := by
  obtain ⟨ε, hε, hmass⟩ := hc.exists_mass_error h
  have hτ' : 0 < τ - 1 := sub_pos.2 hτ
  filter_upwards [hy, hmass, hε.eventually_lt_const hδ.1,
    hc.eventually_mem_heavy h hone hi hδ hy,
    hc.eventually_heavy_small h hone hi hδ hy (le_max_left 1 (τ - 1)⁻¹),
    hc.eventually_heavy_inside h hone hi hδ hy hτ.le] with n hn1 hn2 hn3 hn4 hn5 hn6
  have hσ := hn1.pos
  have hστ : σ n ≤ τ * σ n := le_mul_of_one_le_left hσ.le hτ.le
  obtain ⟨h4, h5⟩ := hn2 (y n) (τ * σ n) (by positivity)
    (by nlinarith [abs_nonneg (y n - x n)]) fun i => Or.inl (by
      have h7 := (mul_le_mul_of_nonneg_right (le_max_right 1 (τ - 1)⁻¹)
        (hc.size_pos n i).le).trans_lt (hn5 i)
      rw [inv_mul_lt_iff₀ hτ'] at h7
      linarith [hn4 i])
  rw [inflow_eq fun i _ => (hn4 i).trans_le hστ] at h5
  have h6 := hn1.le_mass.trans (measure_mono (ball_subset_ball hστ))
  rw [ENNReal.ofReal_le_iff_le_toReal h4, totalMass] at h6
  linarith [(abs_le.1 h5).2]

/-- The action of smaller half circles about allowed centres. -/
theorem eventually_halfAction_le {a : ℝ} (ha : ∀ i, V.action (e i) < 0 → a = 0) {τ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) :
    ∀ᶠ n in atTop, (∀ i, |p n i - (y n + σ n * a)| + r n i < τ * σ n ∨
        τ * σ n + r n i < |p n i - (y n + σ n * a)|) →
      (T n).halfAction (u n) (y n + σ n * a) (τ * σ n) ≤ V.action c - δ / 2 := by
  obtain ⟨ε, hε, hmass⟩ := hc.exists_mass_error h
  filter_upwards [hy, hmass, hε.eventually_lt_const (half_pos hδ.1),
    hc.eventually_heavy_inside h hone hi hδ hy (le_add_of_nonneg_left (abs_nonneg a))]
    with n hn1 hn2 hn3 hn4 hn5
  have hσ := hn1.pos
  have hmem : y n + σ n * a ∈ centres V (p n) e := fun i hi => by
    rw [hn1.mem i hi, ha i hi, mul_zero, add_zero]
  obtain ⟨-, h5⟩ := hn2 (y n + σ n * a) (τ * σ n) (by positivity) (by
    have h6 := abs_add_le (y n - x n) (σ n * a)
    rw [abs_mul, abs_of_pos hσ] at h6
    rw [add_sub_right_comm]
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg (y n - x n)), abs_nonneg (y n - x n)]) hn5
  rw [inflow_eq fun i hi => by rw [hmem i hi, sub_self, abs_zero]; positivity] at h5
  have h7 := ENNReal.toReal_lt_of_lt_ofReal (hn1.mass_lt _ hmem (τ * σ n) (by nlinarith))
  rw [totalMass] at h7
  linarith [(abs_le.1 h5).1]

end heavy

end IsCluster

/-- A cluster in coordinates in which the half disc of radius one about zero is heavy. -/
structure IsNormalised (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (T : ℕ → Target)
    (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ) (c : ι) (p r : ℕ → κ → ℝ) (e : κ → ι) (δ : ℝ) : Prop
    extends IsCluster 𝒯 L R V T u x ρ c p r e where
  large : ∀ Λ ≥ 1, ∀ᶠ n in atTop, Λ * (|x n| + 1) < ρ n
  abs_lt_one : ∀ᶠ n in atTop, ∀ i, |p n i| < 1
  eq_zero : ∀ᶠ n in atTop, ∀ i, V.action (e i) < 0 → p n i = 0
  small : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 0)
  norm_eq : ∀ᶠ n in atTop, ‖(u n Complex.I).2‖ = 1
  le_halfAction : ∀ τ > 1, ∀ᶠ n in atTop, V.action c - 2 * δ ≤ (T n).halfAction (u n) 0 τ
  halfAction_le : ∀ a : ℝ, (∀ i, V.action (e i) < 0 → a = 0) → ∀ τ > 0, τ ≤ 1 / 2 →
    ∀ᶠ n in atTop, (∀ i, |p n i - a| + r n i < τ ∨ τ + r n i < |p n i - a|) →
      (T n).halfAction (u n) a τ ≤ V.action c - δ / 2

/-- **Normalised coordinates exist.** -/
theorem IsCluster.exists_isNormalised (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (hone : {i | V.action (e i) < 0}.Subsingleton)
    (hi : ∀ i, (∀ j, V.action (e j) < 0 → j = i) → V.action (e i) ≠ V.action c) (hδ : IsGap V δ) :
    ∃ y σ s : ℕ → ℝ, (∀ n, 0 < σ n) ∧ (∀ n, 0 < s n) ∧
      IsNormalised 𝒯 L R V (fun n => (T n).scale (s n)⁻¹)
        (fun n z => scaleFibre (s n) (u n (y n + σ n * z))) (fun n => (x n - y n) / σ n)
        (fun n => ρ n / σ n) c (fun n i => (p n i - y n) / σ n) (fun n i => r n i / σ n) e δ := by
  obtain ⟨y, σ, hσ, hy⟩ := hc.exists_isHeavy h hone hi hδ
  set s : ℕ → ℝ := fun n => if (u n (y n + σ n * Complex.I)).2 = 0 then 1 else
    ‖(u n (y n + σ n * Complex.I)).2‖⁻¹ with hs
  have hs0 : ∀ n, 0 < s n := fun n => by
    simp only [hs]
    split_ifs with h0
    exacts [one_pos, inv_pos.2 (norm_pos_iff.2 h0)]
  have hact : ∀ (n : ℕ) (a τ : ℝ), 0 < τ → ((T n).scale (s n)⁻¹).halfAction
      (fun z => scaleFibre (s n) (u n (y n + σ n * z))) a τ =
        (T n).halfAction (u n) (y n + σ n * a) (τ * σ n) := fun n a τ hτ => by
    rw [Target.halfAction_scale (u := fun z => u n (y n + σ n * z)) (hs0 n) hτ,
      Target.halfAction_comp_affine (hσ n) hτ, mul_comm τ]
  refine ⟨y, σ, s, hσ, hs0, hc.comp_affine h hσ hs0, fun Λ hΛ => ?_, ?_, ?_, fun i => ?_,
    ?_, fun τ hτ => ?_, fun a ha τ hτ hτ' => ?_⟩
  · filter_upwards [hc.eventually_heavy_inside h hone hi hδ hy hΛ] with n hn
    have h1 := hσ n
    rw [abs_div, abs_of_pos h1, abs_sub_comm, lt_div_iff₀ h1, mul_assoc, add_mul,
      div_mul_cancel₀ _ h1.ne', one_mul]
    exact hn
  · filter_upwards [hc.eventually_mem_heavy h hone hi hδ hy] with n hn i
    rw [abs_div, abs_of_pos (hσ n), div_lt_one (hσ n)]
    exact hn i
  · filter_upwards [hy] with n hn i hi
    rw [hn.mem i hi, sub_self, zero_div]
  · refine tendsto_order.2 ⟨fun a ha => .of_forall fun n =>
      ha.trans (div_pos (hc.size_pos n i) (hσ n)), fun a ha => ?_⟩
    filter_upwards [hc.eventually_heavy_small h hone hi hδ hy (le_max_left 1 a⁻¹)] with n hn
    have h1 := (mul_le_mul_of_nonneg_right (le_max_right 1 a⁻¹)
      (hc.size_pos n i).le).trans_lt (hn i)
    rwa [inv_mul_lt_iff₀ ha, ← div_lt_iff₀ (hσ n)] at h1
  · filter_upwards [hc.isBoundedCurve 1 le_rfl, hc.eventually_heavy_inside h hone hi hδ hy le_rfl,
      hc.eventually_heavy_small h hone hi hδ hy le_rfl] with n hn hn1 hn2
    have h1 := hσ n
    have h2 : (u n (y n + σ n * Complex.I)).2 ≠ 0 := by
      refine hn.mapsTo ⟨⟨?_, fun h3 => ?_⟩, ?_⟩
      · have h4 := norm_add_le ((y n - x n : ℝ) : ℂ) (σ n * Complex.I)
        rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos h1] at h4
        rw [mem_ball_iff_norm, add_sub_right_comm, ← Complex.ofReal_sub]
        linarith
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h3
        have h4 := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hi)
        rw [show (y n + σ n * Complex.I - p n i : ℂ).im = σ n by simp, abs_of_pos h1] at h4
        linarith [hn2 i]
      · simp [upperHalf, h1.le]
    have h3 := norm_pos_iff.2 h2
    show ‖s n • (u n (y n + σ n * Complex.I)).2‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs0 n), hs]
    simp only [if_neg h2]
    exact inv_mul_cancel₀ h3.ne'
  · filter_upwards [hc.eventually_le_halfAction h hone hi hδ hy hτ] with n hn
    rw [hact n _ _ (one_pos.trans hτ)]
    simpa using hn
  · filter_upwards [hc.eventually_halfAction_le h hone hi hδ hy ha hτ hτ'] with n hn hoff
    rw [hact n _ _ hτ]
    refine hn fun i => ?_
    have h1 := hσ n
    have h2 : |p n i - (y n + σ n * a)| = |(p n i - y n) / σ n - a| * σ n := by
      rw [← abs_of_pos h1, ← abs_mul, abs_of_pos h1, sub_mul, div_mul_cancel₀ _ h1.ne', mul_comm a,
        sub_sub]
    have h3 : r n i = r n i / σ n * σ n := (div_mul_cancel₀ _ h1.ne').symm
    rw [h2, h3, ← add_mul, ← add_mul]
    exact (hoff i).imp (fun h => mul_lt_mul_of_pos_right h h1) fun h => mul_lt_mul_of_pos_right h h1

omit [Fintype κ] in
theorem IsNormalised.comp (hn : IsNormalised 𝒯 L R V T u x ρ c p r e δ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    IsNormalised 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n)) (fun n => x (φ n))
      (fun n => ρ (φ n)) c (fun n => p (φ n)) (fun n => r (φ n)) e δ where
  toIsCluster := hn.toIsCluster.comp hφ
  large Λ hΛ := hφ.tendsto_atTop.eventually (hn.large Λ hΛ)
  abs_lt_one := hφ.tendsto_atTop.eventually hn.abs_lt_one
  eq_zero := hφ.tendsto_atTop.eventually hn.eq_zero
  small i := (hn.small i).comp hφ.tendsto_atTop
  norm_eq := hφ.tendsto_atTop.eventually hn.norm_eq
  le_halfAction τ hτ := hφ.tendsto_atTop.eventually (hn.le_halfAction τ hτ)
  halfAction_le a ha τ hτ hτ' := hφ.tendsto_atTop.eventually (hn.halfAction_le a ha τ hτ hτ')

end KnotContact.Compactness
