/-
Clusters of holomorphic curves without energy.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Clusters
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Necks

/-!
# Clusters without energy

If one of the small ends of a cluster has the action of the large one, and the others have positive
actions, it is the only one, and the cluster is near one translate of one cylinder.

## Main results

* `KnotContact.Compactness.IsSetting.exists_eq_of_isNearTranslate_of_near`: cylinders near one curve
  are equal.
* `KnotContact.Compactness.IsCluster.isBuilding_of_action_eq`: clusters without energy.
-/

open Set Filter Topology MeasureTheory Metric

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι}

/-- **Cylinders near one curve.**  Two cylinders with one action that are near a curve on a half
annulus, up to translations and a small motion of the centre, are equal. -/
theorem IsSetting.exists_eq_of_isNearTranslate_of_near (h : IsSetting 𝒯 L R V) :
    ∃ δ > 0, ∀ i j, V.action i = V.action j → ∀ (v : ℂ → Phase) (x y t : ℝ), 0 < t →
      |x - y| ≤ δ * t → (∀ z ∈ upperHalf, t ≤ ‖z - x‖ → ‖z - x‖ ≤ 2 * t → v z ∈ punctured) →
        IsNearTranslate (V.map i) δ v x t (2 * t) →
          IsNearTranslate (V.map j) δ v y (t / 2) (3 * t) → i = j := by
  obtain ⟨η, hη, H⟩ := exists_eq_of_near h
  set δ := min (1 / 2) (η / 4) with hδ
  have hδ0 : 0 < δ := lt_min one_half_pos (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ η / 4 := min_le_right _ _
  refine ⟨δ, hδ0, fun i j hij v x y t ht hxy hv ⟨s, hs, h1⟩ ⟨s', hs', h2⟩ => ?_⟩
  refine H i j hij (s⁻¹ * s') (y - x) t (by positivity) ht ?_ fun w hw hwt hwt' => ?_
  · rw [abs_sub_comm]
    exact hxy.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  have hw0 : w ≠ 0 := norm_pos_iff.1 (ht.trans_le hwt)
  have hz : (x : ℂ) + w ∈ upperHalf := by simpa [upperHalf] using hw
  have hzx : (x : ℂ) + w - x = w := add_sub_cancel_left _ _
  have hzy : (x : ℂ) + w - y = w - (y - x : ℝ) := by
    push_cast
    ring
  have hxy' : ‖((y - x : ℝ) : ℂ)‖ ≤ t / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact hxy.trans ((mul_le_mul_of_nonneg_right hδ1 ht.le).trans_eq (by ring))
  have h3 := h1 (x + w) hz (by rwa [hzx]) (by rwa [hzx])
  have h4 : t / 2 ≤ ‖w - (y - x : ℝ)‖ := by linarith [norm_sub_norm_le w (y - x : ℝ)]
  have h5 := h2 (x + w) hz (by rwa [hzy]) (by
    rw [hzy]
    linarith [norm_sub_le w (y - x : ℝ)])
  rw [hzx] at h3
  rw [hzy] at h5
  have hu : (v (x + w)).2 ≠ 0 := hv _ hz (by rwa [hzx]) (by rwa [hzx])
  have hwy : w - (y - x : ℝ) ∈ upperHalf := by simpa [upperHalf] using hw
  have hi : (scaleFibre s (V.map i w)).2 ≠ 0 := smul_ne_zero hs.ne' (map_snd_ne_zero h i hw hw0)
  have hj : (scaleFibre s' (V.map j (w - (y - x : ℝ)))).2 ≠ 0 :=
    smul_ne_zero hs'.ne' (map_snd_ne_zero h j hwy (norm_pos_iff.1 (by linarith)))
  have h6 := relDist_le_two_mul hu hi (h3.trans hδ1)
  have h7 := relDist_le hu hj (scaleFibre s (V.map i w))
  have h8 : relDist (V.map i w) (scaleFibre (s⁻¹ * s') (V.map j (w - (y - x : ℝ)))) =
      relDist (scaleFibre s (V.map i w)) (scaleFibre s' (V.map j (w - (y - x : ℝ)))) := by
    rw [← relDist_scaleFibre hs, scaleFibre_scaleFibre, mul_inv_cancel_left₀ hs.ne']
  rw [h8]
  have h9 := relDist_nonneg (scaleFibre s (V.map i w)) (v (x + w))
  nlinarith [relDist_nonneg (v (x + w)) (scaleFibre s' (V.map j (w - (y - x : ℝ))))]

/-- A cluster with one small end, of the action of the large one, has the same cylinder at both, and
it is near translates of it on short pieces. -/
theorem IsCluster.eventually_forall_isNearTranslate (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) {i : κ} (heq : ∀ j, j = i)
    (hi : V.action (e i) = V.action c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, e i = c ∧ ∀ t ∈ Icc (r n i) (ρ n),
      IsNearTranslate (V.map c) η (u n) (p n i) (t / 2) (2 * t) := by
  have := h.isSetting.finite
  have : Unique κ := ⟨⟨i⟩, heq⟩
  obtain ⟨δ, hδ, hδ'⟩ := h.isSetting.exists_eq_of_isNearTranslate_of_near
  -- the gap between the actions
  obtain ⟨g, hg, hg'⟩ : ∃ g > 0, ∀ j, |V.action c - V.action j| ≤ 2 * g →
      V.action j = V.action c := by
    have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ j, |V.action c - V.action j| ≤ 2 * g →
        V.action j = V.action c := eventually_all.2 fun j => by
      by_cases hj : V.action j = V.action c
      · exact Eventually.of_forall fun _ _ => hj
      · have h2 : Tendsto (fun g : ℝ => 2 * g) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_const_mul 2).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds
        exact (h2.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 (Ne.symm hj)))).mono
          fun g hg h3 => absurd hg h3.not_gt
    obtain ⟨g, hg, hg0⟩ := (h1.and eventually_mem_nhdsWithin).exists
    exact ⟨g, hg0, hg⟩
  have hc0 : 0 < |V.action c| := abs_pos.2 (h.isSetting.action_ne_zero c)
  set η' := min (min η δ) (min g (|V.action c| / 3)) with hη'
  have hη0 : 0 < η' := lt_min (lt_min hη hδ) (lt_min hg (by positivity))
  obtain ⟨ε, hε, Λ, hΛ, H⟩ := h.exists_isNearTranslate hη0
  have h2Λ : 1 ≤ 2 * Λ := by linarith
  have hE := (hc.tendsto_energy h h2Λ).1
  rw [Fintype.sum_unique, heq default, hi, sub_self, ENNReal.ofReal_zero] at hE
  filter_upwards [H, hE.eventually_le_const (ENNReal.ofReal_pos.2 hε), hc.isBoundedCurve _ h2Λ,
    hc.inside i 6, hc.inside i (2 / δ),
    (hc.ends_action i 1 one_pos).eventually (closedBall_mem_nhds _ hη0),
    hc.ends i 3 (by norm_num) δ hδ, hc.top 4 (by norm_num) δ hδ]
    with n H hE hu hin hin' hact hends htop
  have hr := hc.size_pos n i
  have hρ := hc.radius_pos n
  have hpx := abs_nonneg (p n i - x n)
  have hη1 : η' ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η' ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η' ≤ g := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η' ≤ |V.action c| / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ∀ z : ℂ, r n i / (2 * Λ) < ‖z - p n i‖ → ‖z - p n i‖ ≤ Λ * ρ n →
      z ∈ ball (x n : ℂ) (2 * Λ * ρ n) \ ⋃ j, closedBall (p n j : ℂ) (r n j / (2 * Λ)) := by
    refine fun z h1 h2 => ⟨mem_ball_iff_norm.2 ?_, fun h3 => ?_⟩
    · have h4 : ‖(p n i : ℂ) - x n‖ = |p n i - x n| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h5 := norm_sub_le_norm_sub_add_norm_sub z (p n i : ℂ) (x n)
      nlinarith
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h3
      rw [heq j, mem_closedBall_iff_norm] at hj
      exact h1.not_ge hj
  have hΛr : r n i / (2 * Λ) < r n i := div_lt_self hr (by linarith)
  have hΛr' : r n i / (2 * Λ) < r n i / Λ := div_lt_div_of_pos_left hr (by linarith) (by linarith)
  have hΛρ : ρ n ≤ Λ * ρ n := le_mul_of_one_le_left hρ.le hΛ
  have hneck : {z : ℂ | r n i / Λ < ‖z - p n i‖ ∧ ‖z - p n i‖ < Λ * ρ n} ⊆
      ball (x n : ℂ) (2 * Λ * ρ n) \ ⋃ j, closedBall (p n j : ℂ) (r n j / (2 * Λ)) := fun z hz =>
    hsub z (hΛr'.trans hz.1) hz.2.le
  have hmem : ∀ z ∈ upperHalf, r n i ≤ ‖z - p n i‖ → ‖z - p n i‖ ≤ ρ n → u n z ∈ punctured :=
    fun z hz h1 h2 => hu.mapsTo ⟨hsub z (hΛr.trans_le h1) (h2.trans hΛρ), hz⟩
  rw [one_mul, Real.dist_eq, hi] at hact
  have hrρ : r n i ≤ ρ n := by linarith
  have hopen : IsOpen {z : ℂ | r n i / Λ < ‖z - p n i‖ ∧ ‖z - p n i‖ < Λ * ρ n} :=
    (isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const)
  rcases H (u n) (p n i) (r n i) (ρ n) hr hrρ (hu.mono hopen hneck)
    ((lintegral_mono_set (inter_subset_inter_left _ hneck)).trans hE) with h1 | ⟨j, h1⟩
  · have h2 := h1 _ (left_mem_Icc.2 hrρ)
    linarith [abs_sub_abs_le_abs_sub (V.action c) ((T n).halfAction (u n) (p n i) (r n i)),
      abs_sub_comm (V.action c) ((T n).halfAction (u n) (p n i) (r n i))]
  · have h3 := (h1 _ (left_mem_Icc.2 hrρ)).2
    have h4 := hg' j <| by
      linarith [abs_sub_le (V.action c) ((T n).halfAction (u n) (p n i) (r n i)) (V.action j),
        abs_sub_comm (V.action c) ((T n).halfAction (u n) (p n i) (r n i))]
    have h5 : j = e i := hδ' j (e i) (h4.trans hi.symm) (u n) (p n i) (p n i) (r n i) hr
      (by rw [sub_self, abs_zero]; positivity)
      (fun z hz hz1 hz2 => hmem z hz hz1 (by linarith))
      ((h1 _ (left_mem_Icc.2 hrρ)).1.mono hη2 (by linarith) le_rfl)
      (hends.mono le_rfl (by linarith) le_rfl)
    have h6 : j = c := hδ' j c h4 (u n) (p n i) (x n) (ρ n / 2) (half_pos hρ)
      (by
        have h7 : 2 / δ * |p n i - x n| ≤ ρ n := by nlinarith [div_pos two_pos hδ]
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h7
        linarith)
      (fun z hz hz1 hz2 => hmem z hz (by linarith) (by linarith))
      ((h1 (ρ n / 2) ⟨by linarith, by linarith⟩).1.mono hη2 (by linarith) le_rfl)
      (htop.mono le_rfl (by linarith) (by linarith))
    exact ⟨h5.symm.trans h6, fun t ht => h6 ▸ (h1 t ht).1.mono hη1 le_rfl le_rfl⟩

/-- For targets in a setting it is near one translate. -/
theorem IsCluster.eventually_isNearTranslate (h : IsSetting 𝒯 L R V)
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) {i : κ} (heq : ∀ j, j = i)
    (hi : V.action (e i) = V.action c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, e i = c ∧ IsNearTranslate (V.map c) η (u n) (p n i) (r n i) (ρ n) := by
  obtain ⟨η', hη', H⟩ := h.stiff c η hη
  filter_upwards [hc.eventually_forall_isNearTranslate (h.isLimitSetting hc.mem) heq hi hη',
    hc.isBoundedCurve 3 (by norm_num), hc.inside i 6] with n hn hu hin
  have hr := hc.size_pos n i
  have hpx := abs_nonneg (p n i - x n)
  refine ⟨hn.1, H (T n) (hc.mem n) (u n) (p n i) (r n i) (ρ n) hr (by linarith)
    (hu.mono (isOpen_annulus _ _ _) fun z hz => ⟨mem_ball_iff_norm.2 ?_, fun h3 => ?_⟩)
    fun t ht ht' => (hn.2 t ⟨ht, by linarith⟩).mono le_rfl (by linarith) le_rfl⟩
  · have h4 : ‖(p n i : ℂ) - x n‖ = |p n i - x n| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h5 := norm_sub_le_norm_sub_add_norm_sub z (p n i : ℂ) (x n)
    linarith [hz.2]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h3
    rw [heq j, mem_closedBall_iff_norm] at hj
    linarith [hz.1]

/-- **A cluster without energy.**  If one of the small ends of a cluster has the action of the large
one, and no other has negative action, there is no other end, and the cluster is near one translate
of one cylinder. -/
theorem IsCluster.isBuilding_of_action_eq (h : IsSetting 𝒯 L R V) [Finite κ]
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) {i : κ} (hone : ∀ j, V.action (e j) < 0 → j = i)
    (hi : V.action (e i) = V.action c) :
    IsBuilding 𝒯 L R V T u x ρ c p r e := by
  have := Fintype.ofFinite κ
  have hpos : ∀ j, j ≠ i → 0 < V.action (e j) := fun j hj =>
    (not_lt.1 fun h0 => hj (hone j h0)).lt_of_ne (h.action_ne_zero _).symm
  have heq : ∀ j, j = i := fun j => by
    by_contra hj
    have h1 := (hc.tendsto_energy (h.isLimitSetting hc.mem) le_rfl).2
    rw [← hi] at h1
    exact (Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hpos j hj)
      fun k _ hk => (hpos k hk).le).not_ge h1
  obtain ⟨n, hn, -⟩ := (hc.eventually_isNearTranslate h heq hi one_pos).exists
  exact .cylinder hc i heq hn fun η hη =>
    (hc.eventually_isNearTranslate h heq hi hη).mono fun n hn => hn.2

end KnotContact.Compactness
