/-
Subsequences, affine coordinates and energies of clusters of holomorphic curves.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Stokes

/-!
# Clusters

Clusters and buildings pass to subsequences, and clusters may be read in other affine coordinates.
The energy of a cluster tends to the difference of the actions of its ends.  Discs are clusters, for
large half circles and for small ones about their punctures.

## Main definitions

* `KnotContact.Compactness.IsSided`: clusters with at most one small end of negative action, which
  separates edges in disjoint parts of the boundary.
* `KnotContact.Compactness.TendstoCylinder`: sequences of cylinders that converge.

## Main results

* `KnotContact.Compactness.IsBuilding.comp`: subsequences of buildings.
* `KnotContact.Compactness.IsCluster.comp_affine`: clusters in affine coordinates.
* `KnotContact.Compactness.IsCluster.tendsto_energy`: the energy of a cluster.
* `KnotContact.Compactness.IsCluster.of_isDisc`: discs are clusters.
* `KnotContact.Compactness.IsCluster.of_tendstoCylinder`: discs whose ends converge are clusters.
-/

open Set Filter Topology Metric

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι}

/-- A subsequence of a cluster. -/
theorem IsCluster.comp (hc : IsCluster 𝒯 L R V T u x ρ c p r e) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsCluster 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n)) (fun n => x (φ n)) (fun n => ρ (φ n)) c
      (fun n => p (φ n)) (fun n => r (φ n)) e where
  mem _ := hc.mem _
  radius_pos _ := hc.radius_pos _
  size_pos _ := hc.size_pos _
  inside i Λ := hφ.tendsto_atTop.eventually (hc.inside i Λ)
  apart i j hij Λ := hφ.tendsto_atTop.eventually (hc.apart i j hij Λ)
  isBoundedCurve Λ hΛ := hφ.tendsto_atTop.eventually (hc.isBoundedCurve Λ hΛ)
  top Λ hΛ η hη := hφ.tendsto_atTop.eventually (hc.top Λ hΛ η hη)
  top_action t ht := (hc.top_action t ht).comp hφ.tendsto_atTop
  ends i Λ hΛ η hη := hφ.tendsto_atTop.eventually (hc.ends i Λ hΛ η hη)
  ends_action i t ht := (hc.ends_action i t ht).comp hφ.tendsto_atTop

/-- A subsequence that converges to a disc. -/
theorem IsDiscLimit.comp {y σ s t : ℕ → ℝ} {T' : Target} {Z : Finset ℝ} {e' : ℝ → ι}
    {w : ℂ → Phase} (h : IsDiscLimit L R V T u x ρ c y σ s t T' Z e' w) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    IsDiscLimit L R V (fun n => T (φ n)) (fun n => u (φ n)) (fun n => x (φ n)) (fun n => ρ (φ n)) c
      (fun n => y (φ n)) (fun n => σ (φ n)) (fun n => s (φ n)) (fun n => t (φ n)) T' Z e' w where
  scale_pos _ := h.scale_pos _
  inside Λ := hφ.tendsto_atTop.eventually (h.inside Λ)
  hasCylinderEnds := h.hasCylinderEnds
  density_ne_zero := h.density_ne_zero
  tendsto_target := ⟨h.tendsto_target.1.comp hφ.tendsto_atTop,
    h.tendsto_target.2.comp hφ.tendsto_atTop⟩
  tendsto_radius := h.tendsto_radius.comp hφ.tendsto_atTop
  near η hη := hφ.tendsto_atTop.eventually (h.near η hη)

/-- A subsequence of a building. -/
theorem IsBuilding.comp (hc : IsBuilding 𝒯 L R V T u x ρ c p r e) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    IsBuilding 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n)) (fun n => x (φ n)) (fun n => ρ (φ n)) c
      (fun n => p (φ n)) (fun n => r (φ n)) e := by
  induction hc with
  | cylinder hc i eq end_eq near =>
    exact .cylinder (hc.comp hφ) i eq end_eq fun η hη => hφ.tendsto_atTop.eventually (near η hη)
  | disc hc mem hlim f hf hpos _ ih =>
    exact .disc (hc.comp hφ) mem (hlim.comp hφ) f hf hpos ih

/-- A cluster in other affine coordinates and up to translations. -/
theorem IsCluster.comp_affine (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) {y σ s : ℕ → ℝ} (hσ : ∀ n, 0 < σ n)
    (hs : ∀ n, 0 < s n) :
    IsCluster 𝒯 L R V (fun n => (T n).scale (s n)⁻¹)
      (fun n z => scaleFibre (s n) (u n (y n + σ n * z))) (fun n => (x n - y n) / σ n)
      (fun n => ρ n / σ n) c (fun n i => (p n i - y n) / σ n) (fun n i => r n i / σ n) e := by
  have hxy : ∀ n a, y n + σ n * ((a - y n) / σ n) = a := fun n a => by
    rw [mul_div_cancel₀ _ (hσ n).ne', add_sub_cancel]
  have hmul : ∀ n (t a : ℝ), σ n * (t * (a / σ n)) = t * a := fun n t a => by
    rw [mul_left_comm, mul_div_cancel₀ _ (hσ n).ne']
  have hdiv : ∀ n (t a : ℝ), σ n * (a / σ n / t) = a / t := fun n t a => by
    rw [← mul_div_assoc, mul_div_cancel₀ _ (hσ n).ne']
  have hact : ∀ n (a t b : ℝ), 0 < t → 0 < b → ((T n).scale (s n)⁻¹).halfAction
      (fun z => scaleFibre (s n) (u n (y n + σ n * z))) ((a - y n) / σ n) (t * (b / σ n)) =
        (T n).halfAction (u n) a (t * b) := fun n a t b ht hb => by
    have hb' : 0 < t * (b / σ n) := mul_pos ht (div_pos hb (hσ n))
    rw [Target.halfAction_scale (u := fun z => u n (y n + σ n * z)) (hs n) hb',
      Target.halfAction_comp_affine (hσ n) hb', hxy, hmul]
  have habs : ∀ n a b, |(a - y n) / σ n - (b - y n) / σ n| = |a - b| / σ n := fun n a b => by
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (hσ n)]
  have hnorm : ∀ n (a : ℝ) (z : ℂ), ‖z - ((a - y n) / σ n : ℝ)‖ = ‖y n + σ n * z - a‖ / σ n := by
    intro n a z
    have h1 : y n + σ n * z - a = σ n * (z - ((a - y n) / σ n : ℝ)) := by
      rw [mul_sub, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hσ n).ne', Complex.ofReal_sub]
      ring
    rw [h1, norm_mul, Complex.norm_of_nonneg (hσ n).le, mul_div_cancel_left₀ _ (hσ n).ne']
  refine ⟨fun n => h.isFamily.scale_mem _ (hc.mem n) _ (inv_pos.2 (hs n)),
    fun n => div_pos (hc.radius_pos n) (hσ n), fun n i => div_pos (hc.size_pos n i) (hσ n),
    fun i Λ => (hc.inside i Λ).mono fun n hn => ?_,
    fun i j hij Λ => (hc.apart i j hij Λ).mono fun n hn => ?_,
    fun Λ hΛ => (hc.isBoundedCurve Λ hΛ).mono fun n hn => ?_,
    fun Λ hΛ η hη => (hc.top Λ hΛ η hη).mono fun n hn => ?_,
    fun t ht => (hc.top_action t ht).congr fun n => (hact n _ t _ ht (hc.radius_pos n)).symm,
    fun i Λ hΛ η hη => (hc.ends i Λ hΛ η hη).mono fun n hn => ?_,
    fun i t ht => (hc.ends_action i t ht).congr fun n => (hact n _ t _ ht (hc.size_pos n i)).symm⟩
  · rw [habs, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (hσ n).le
  · rw [habs, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (hσ n).le
  · have h1 := hn.comp_affine h.isFamily h.isLagrangianCone (hc.mem n) (hσ n) (y n) (hs n)
    convert h1 using 1
    ext z
    simp only [Set.mem_sdiff, mem_iUnion, mem_preimage, mem_ball_iff_norm, mem_closedBall_iff_norm,
      hnorm, ← mul_div_assoc, div_right_comm _ (σ n) Λ, div_lt_div_iff_of_pos_right (hσ n),
      div_le_div_iff_of_pos_right (hσ n)]
  · rw [h.isSetting.isNearTranslate_comp_affine (hσ n) (hs n) (div_pos (div_pos (hc.radius_pos n)
      (hσ n)) (one_pos.trans_le hΛ)), hxy, hdiv, hmul]
    exact hn
  · rw [h.isSetting.isNearTranslate_comp_affine (hσ n) (hs n) (div_pos (div_pos (hc.size_pos n i)
      (hσ n)) (one_pos.trans_le hΛ)), hxy, hdiv, hmul]
    exact hn

/-- At most one of the small ends of a cluster has negative action.  The edges right of it and those
left of it lie in disjoint parts of the boundary. -/
structure IsSided (V : Cylinders ι) (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ) (p r : ℕ → κ → ℝ)
    (e : κ → ι) : Prop where
  subsingleton : {i | V.action (e i) < 0}.Subsingleton
  sides : ∀ i, V.action (e i) < 0 → ∃ L₀ L₁ : Set Phase, IsLagrangianCone L₀ ∧
    IsLagrangianCone L₁ ∧ Disjoint L₀ L₁ ∧ ∀ᶠ n in atTop, ∀ a : ℝ, |a - x n| ≤ ρ n →
      (∀ j, r n j ≤ |a - p n j|) → (p n i < a → u n a ∈ L₁) ∧ (a < p n i → u n a ∈ L₀)

theorem IsSided.comp (hs : IsSided V u x ρ p r e) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsSided V (fun n => u (φ n)) (fun n => x (φ n)) (fun n => ρ (φ n)) (fun n => p (φ n))
      (fun n => r (φ n)) e :=
  ⟨hs.subsingleton, fun i hi =>
    let ⟨L₀, L₁, h₀, h₁, hL, h⟩ := hs.sides i hi
    ⟨L₀, L₁, h₀, h₁, hL, hφ.tendsto_atTop.eventually h⟩⟩

/-- The edges in other affine coordinates. -/
theorem IsSided.comp_affine (h : IsSided V u x ρ p r e) {y σ s : ℕ → ℝ} (hσ : ∀ n, 0 < σ n)
    (hs : ∀ n, 0 < s n) :
    IsSided V (fun n z => scaleFibre (s n) (u n (y n + σ n * z))) (fun n => (x n - y n) / σ n)
      (fun n => ρ n / σ n) (fun n i => (p n i - y n) / σ n) (fun n i => r n i / σ n) e := by
  refine ⟨h.subsingleton, fun i hi => ?_⟩
  obtain ⟨L₀, L₁, h₀, h₁, hL, h1⟩ := h.sides i hi
  refine ⟨L₀, L₁, h₀, h₁, hL, h1.mono fun n hn a ha hr => ?_⟩
  have habs : ∀ b, |a - (b - y n) / σ n| = |y n + σ n * a - b| / σ n := fun b => by
    rw [← abs_of_pos (hσ n), ← abs_div, abs_of_pos (hσ n)]
    congr 1
    field_simp [(hσ n).ne']
    ring
  obtain ⟨h2, h3⟩ := hn (y n + σ n * a)
    (by rwa [habs, div_le_div_iff_of_pos_right (hσ n)] at ha) fun j => by
      have := hr j
      rwa [habs, div_le_div_iff_of_pos_right (hσ n)] at this
  push_cast at h2 h3
  rw [div_lt_iff₀' (hσ n), lt_div_iff₀' (hσ n), sub_lt_iff_lt_add', lt_sub_iff_add_lt']
  exact ⟨fun h => h₁.scale_mem _ (h2 h) _ (hs n), fun h => h₀.scale_mem _ (h3 h) _ (hs n)⟩

/-- The energy of a cluster tends to the difference of the actions of its ends. -/
theorem IsCluster.tendsto_energy (h : IsLimitSetting 𝒯 𝒯₀ L R V T) [Fintype κ]
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Tendsto (fun n => (T n).energy upperHalf
        (ball (x n : ℂ) (Λ * ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i / Λ)) (u n)) atTop
      (𝓝 (ENNReal.ofReal (V.action c - ∑ i, V.action (e i)))) ∧
      ∑ i, V.action (e i) ≤ V.action c := by
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have h1 : ∀ᶠ n in atTop, ∑ i, (T n).halfAction (u n) (p n i) (Λ⁻¹ * r n i) ≤
      (T n).halfAction (u n) (x n) (Λ * ρ n) ∧ (T n).energy upperHalf
        (ball (x n : ℂ) (Λ * ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i / Λ)) (u n) =
          ENNReal.ofReal ((T n).halfAction (u n) (x n) (Λ * ρ n) -
            ∑ i, (T n).halfAction (u n) (p n i) (Λ⁻¹ * r n i)) := by
    filter_upwards [hc.isBoundedCurve (Λ + 1) (by linarith),
      eventually_all.2 fun i => hc.inside i 2, eventually_all.2 fun i => eventually_all.2 fun j =>
        eventually_all.2 fun hij => hc.apart i j hij 2] with n hn hin hap
    have hr : ∀ i, r n i / Λ ≤ r n i := fun i => div_le_self (hc.size_pos n i).le hΛ
    have hρ : ρ n ≤ Λ * ρ n := le_mul_of_one_le_left (hc.radius_pos n).le hΛ
    simp only [inv_mul_eq_div]
    refine h.isFamily.energy_eq h.isLagrangianCone (hc.mem n) hn.toIsCurve
      (mul_pos hΛ0 (hc.radius_pos n)) (fun i => div_pos (hc.size_pos n i) hΛ0) (fun i => ?_)
      (fun i j hij => ?_) fun z hz => ⟨?_, ?_⟩
    · linarith [hin i, hr i, hc.size_pos n i, abs_nonneg (p n i - x n)]
    · linarith [hap i j hij, hr i, hr j, hc.size_pos n i, hc.size_pos n j]
    · refine closedBall_subset_ball ?_ hz.1.1
      linarith [hc.radius_pos n]
    · intro hz'
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
      exact hz.1.2 (mem_iUnion.2 ⟨i, closedBall_subset_ball (div_lt_div_of_pos_left
        (hc.size_pos n i) hΛ0 (lt_add_one Λ)) hi⟩)
  have h2 : Tendsto (fun n => ∑ i, (T n).halfAction (u n) (p n i) (Λ⁻¹ * r n i)) atTop
      (𝓝 (∑ i, V.action (e i))) :=
    tendsto_finsetSum _ fun i _ => hc.ends_action i _ (inv_pos.2 hΛ0)
  exact ⟨(ENNReal.tendsto_ofReal ((hc.top_action Λ hΛ0).sub h2)).congr' (h1.mono fun n hn =>
    hn.2.symm), le_of_tendsto_of_tendsto h2 (hc.top_action Λ hΛ0) (h1.mono fun n hn => hn.1)⟩

/-- Half circles of a disc on which it is near its cylinders, up to the factor `N`. -/
theorem HasCylinderEnds.exists_radii {T : Target} {Z : Finset ℝ} {e : ℝ → ι} {w : ℂ → Phase}
    (hw : HasCylinderEnds T L R V Z c e w) {N : ℝ} (hN : 0 < N) :
    ∃ ρ r : ℝ, N ≤ ρ ∧ 0 < r ∧ r ≤ N⁻¹ ∧ (∀ a ∈ Z, N * (|a| + r) ≤ ρ) ∧
      (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → N * (r + r) ≤ |a - b|) ∧
      (∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, ρ / N ≤ ‖z‖ →
        relDist (w z) (scaleFibre s (V.map c z)) ≤ N⁻¹) ∧
      (∀ t, ρ / N ≤ t → |T.halfAction w 0 t - V.action c| ≤ N⁻¹) ∧
      (∀ a ∈ Z, ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, z ≠ a → ‖z - a‖ ≤ N * r →
        relDist (w z) (scaleFibre s (V.map (e a) (z - a))) ≤ N⁻¹) ∧
      ∀ a ∈ Z, ∀ t, 0 < t → t ≤ N * r → |T.halfAction w a t - V.action (e a)| ≤ N⁻¹ := by
  have hN' := inv_pos.2 hN
  have h0 : Tendsto (fun r : ℝ => N * r) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const_mul N).tendsto' 0 0 (mul_zero N)).mono_left nhdsWithin_le_nhds
  have h00 : Tendsto (fun r : ℝ => N * (r + r)) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun r : ℝ => N * (r + r)).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → N * (r + r) ≤ |a - b| :=
    (eventually_all_finset Z).2 fun a _ => (eventually_all_finset Z).2 fun b _ =>
      eventually_all.2 fun hab => h00.eventually_le_const (abs_pos.2 (sub_ne_zero.2 hab))
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ Z, ∃ s : ℝ, 0 < s ∧ ∀ z ∈ upperHalf, z ≠ a →
      ‖z - a‖ ≤ N * r → relDist (w z) (scaleFibre s (V.map (e a) (z - a))) ≤ N⁻¹ := by
    refine (eventually_all_finset Z).2 fun a ha => ?_
    obtain ⟨s, hs, h⟩ := hw.ends a ha
    obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhdsWithin_iff.1 (h.eventually_le_const hN')
    filter_upwards [h0.eventually_lt_const hε] with r hr
    exact ⟨s, hs, fun z hz hza hzr => hε' ⟨mem_ball_iff_norm.2 (hzr.trans_lt hr), hz, hza⟩⟩
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ Z, ∀ t, 0 < t → t ≤ N * r →
      |T.halfAction w a t - V.action (e a)| ≤ N⁻¹ := by
    refine (eventually_all_finset Z).2 fun a ha => ?_
    obtain ⟨ε, hε, hε'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((hw.ends_action a ha).eventually (closedBall_mem_nhds _ hN'))
    filter_upwards [h0.eventually_lt_const hε] with r hr t ht htr
    exact hε' ⟨ht, htr.trans_lt hr⟩
  obtain ⟨r, hr1, hr2, hr3, hr0, hr⟩ := (h1.and (h2.and (h3.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hN')))))).exists
  have hdiv : Tendsto (fun ρ : ℝ => ρ / N) atTop atTop := tendsto_id.atTop_div_const hN
  obtain ⟨s, hs, h⟩ := hw.top
  obtain ⟨B, hB⟩ := ((hasBasis_cobounded_norm.inf_principal _).eventually_iff.1
    (h.eventually_le_const hN'))
  obtain ⟨C, hC⟩ := eventually_atTop.1 (hw.top_action.eventually (closedBall_mem_nhds _ hN'))
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρ4⟩ := ((eventually_ge_atTop N).and (((eventually_all_finset Z).2
    fun a _ => eventually_ge_atTop (N * (|a| + r))).and ((hdiv.eventually_ge_atTop B).and
      (hdiv.eventually_ge_atTop C)))).exists
  exact ⟨ρ, r, hρ1, hr0, hr, hρ2, hr1, ⟨s, hs, fun z hz hzρ => hB.2 ⟨hρ3.trans hzρ, hz⟩⟩,
    fun t ht => hC t (hρ4.trans ht), hr2, hr3⟩

/-- The cylinders `i' n` of `V' n` tend to the cylinder `i` of `V`: a map near a translate of the
former on a short piece is near one of the latter, and the actions converge. -/
structure TendstoCylinder {ι' : ℕ → Type*} (V' : ∀ n, Cylinders (ι' n)) (i' : ∀ n, ι' n)
    (V : Cylinders ι) (i : ι) : Prop where
  near : ∀ Λ ≥ 1, ∀ η > 0, ∃ η' > 0, ∀ᶠ n in atTop, ∀ (u : ℂ → Phase) (x t : ℝ), 0 < t →
    IsNearTranslate ((V' n).map (i' n)) η' u x (t / Λ) (Λ * t) →
      IsNearTranslate (V.map i) η u x (t / Λ) (Λ * t)
  action : Tendsto (fun n => (V' n).action (i' n)) atTop (𝓝 (V.action i))

/-- Discs with converging or diverging punctures are clusters, for half circles as large and as
small as wanted, if the cylinders at their ends converge. -/
theorem IsCluster.of_tendstoCylinder {m : ℕ} (hT : ∀ n, T n ∈ 𝒯) {q : ℕ → Fin m → ℝ}
    (hq : ∀ n, StrictMono (q n)) {ι' : ℕ → Type*} {V' : ∀ n, Cylinders (ι' n)} {c' : ∀ n, ι' n}
    (hc : TendstoCylinder V' c' V c) {e : Fin m → ι} {e' : ∀ n, ℝ → ι' n}
    (he : ∀ i, TendstoCylinder V' (fun n => e' n (q n i)) V (e i))
    (hu : ∀ n, HasCylinderEnds (T n) L R (V' n) (Finset.univ.image (q n)) (c' n) (e' n) (u n))
    {N : ℕ → ℝ} (hN1 : ∀ n : ℕ, (n + 1 : ℝ) ≤ N n) :
    ∃ (ρ : ℕ → ℝ) (r : ℕ → Fin m → ℝ), IsCluster 𝒯 L R V T u (fun _ => 0) ρ c q r e ∧
      ∀ n : ℕ, N n ≤ ρ n ∧ ∀ i, r n i ≤ (N n)⁻¹ := by
  have hN : ∀ n : ℕ, 0 < N n := fun n => n.cast_add_one_pos.trans_le (hN1 n)
  choose ρ r hNρ hr hrN hin hap htop htop' hends hends' using fun n => (hu n).exists_radii (hN n)
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left] at hin hap hends hends'
  have hρ : ∀ n, 0 < ρ n := fun n => (hN n).trans_le (hNρ n)
  have hlim : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN1 (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim' : Tendsto (fun n : ℕ => (N n)⁻¹) atTop (𝓝 0) := hlim.inv_tendsto_atTop
  have hact : ∀ {i' : ∀ n, ι' n} {i : ι}, TendstoCylinder V' i' V i → ∀ a : ℕ → ℝ,
      (∀ᶠ n in atTop, |a n - (V' n).action (i' n)| ≤ (N n)⁻¹) →
        Tendsto a atTop (𝓝 (V.action i)) := fun hi a h => by
    simpa using (squeeze_zero_norm' h hlim').add hi.action
  refine ⟨ρ, fun n _ => r n, ⟨hT, hρ, fun n _ => hr n, fun i Λ => ?_, fun i j hij Λ => ?_,
    fun Λ hΛ => Eventually.of_forall fun n => ?_, fun Λ hΛ η hη => ?_, fun t ht => ?_,
    fun i Λ hΛ η hη => ?_, fun i t ht => ?_⟩, fun n => ⟨hNρ n, fun i => hrN n⟩⟩
  · filter_upwards [hlim.eventually_ge_atTop Λ] with n hn
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_right hn (add_nonneg (abs_nonneg _) (hr n).le)).trans
      (@hin n i)
  · filter_upwards [hlim.eventually_ge_atTop Λ] with n hn
    exact (mul_le_mul_of_nonneg_right hn (add_pos (hr n) (hr n)).le).trans
      (hap n ((hq n).injective.ne hij))
  · refine (hu n).toIsBoundedCurve.mono
      (isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall)) fun z hz => ?_
    simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq]
    rintro i rfl
    exact hz.2 (mem_iUnion.2 ⟨i, mem_closedBall_self (div_nonneg (hr n).le (by linarith))⟩)
  · obtain ⟨η', hη', h⟩ := hc.near Λ hΛ η hη
    filter_upwards [h, hlim.eventually_ge_atTop Λ, hlim'.eventually_le_const hη'] with n h hn hn'
    obtain ⟨s, hs, H⟩ := htop n
    refine h _ _ _ (hρ n) ⟨s, hs, fun z hz hz' _ => ?_⟩
    rw [Complex.ofReal_zero, sub_zero] at hz' ⊢
    exact (H z hz ((div_le_div_of_nonneg_left (hρ n).le (by linarith) hn).trans hz')).trans hn'
  · refine hact hc _ ?_
    filter_upwards [hlim'.eventually_le_const ht] with n hn
    refine htop' n _ ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hn (hρ n).le
  · obtain ⟨η', hη', h⟩ := (he i).near Λ hΛ η hη
    filter_upwards [h, hlim.eventually_ge_atTop Λ, hlim'.eventually_le_const hη'] with n h hn hn'
    obtain ⟨s, hs, H⟩ := @hends n i
    refine h _ _ _ (hr n) ⟨s, hs, fun z hz hz' hz'' => (H z hz ?_
      (hz''.trans (mul_le_mul_of_nonneg_right hn (hr n).le))).trans hn'⟩
    rintro rfl
    rw [sub_self, norm_zero] at hz'
    exact (div_pos (hr n) (by linarith)).not_ge hz'
  · refine hact (he i) _ ?_
    filter_upwards [hlim.eventually_ge_atTop t] with n hn
    exact hends' n _ (mul_pos ht (hr n)) (mul_le_mul_of_nonneg_right hn (hr n).le)

/-- Discs with converging or diverging punctures are clusters, for half circles as large and as
small as wanted. -/
theorem IsCluster.of_isDisc_of_le {m : ℕ} (hT : ∀ n, T n ∈ 𝒯) {q : ℕ → Fin m → ℝ}
    (hq : ∀ n, StrictMono (q n)) {e : Fin m → ι} {e' : ℕ → ℝ → ι} (he : ∀ n i, e' n (q n i) = e i)
    (hu : ∀ n, HasCylinderEnds (T n) L R V (Finset.univ.image (q n)) c (e' n) (u n)) {N : ℕ → ℝ}
    (hN1 : ∀ n : ℕ, (n + 1 : ℝ) ≤ N n) :
    ∃ (ρ : ℕ → ℝ) (r : ℕ → Fin m → ℝ), IsCluster 𝒯 L R V T u (fun _ => 0) ρ c q r e ∧
      ∀ n : ℕ, N n ≤ ρ n ∧ ∀ i, r n i ≤ (N n)⁻¹ :=
  have h (i : ι) : TendstoCylinder (fun _ => V) (fun _ => i) V i :=
    ⟨fun _ _ η hη => ⟨η, hη, .of_forall fun _ _ _ _ _ h => h⟩, tendsto_const_nhds⟩
  IsCluster.of_tendstoCylinder hT hq (h c) (fun i => by simpa only [he] using h (e i)) hu hN1

/-- Discs with converging or diverging punctures are clusters. -/
theorem IsCluster.of_isDisc {m : ℕ} (hT : ∀ n, T n ∈ 𝒯) {q : ℕ → Fin m → ℝ}
    (hq : ∀ n, StrictMono (q n)) {e : Fin m → ι} {e' : ℕ → ℝ → ι} (he : ∀ n i, e' n (q n i) = e i)
    (hu : ∀ n, HasCylinderEnds (T n) L R V (Finset.univ.image (q n)) c (e' n) (u n)) :
    ∃ (ρ : ℕ → ℝ) (r : ℕ → Fin m → ℝ), IsCluster 𝒯 L R V T u (fun _ => 0) ρ c q r e ∧
      ∀ n : ℕ, (n : ℝ) ≤ ρ n ∧ ∀ i, r n i ≤ 1 / (n + 1) := by
  obtain ⟨ρ, r, h, h'⟩ :=
    IsCluster.of_isDisc_of_le (N := fun n => n + 1) hT hq he hu fun _ => le_rfl
  exact ⟨ρ, r, h, fun n => ⟨by linarith [(h' n).1], by simpa only [one_div] using (h' n).2⟩⟩

end KnotContact.Compactness
