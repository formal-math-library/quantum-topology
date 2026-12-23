/-
Half discs that shrink to the points where the limit of a cluster has its ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitNear
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Uniform

/-!
# Radii of small half discs

Off half discs about the points of `Z` whose radii tend to zero slowly the curves converge
uniformly to the limit.  In these half discs they are again a cluster.

## Main results

* `KnotContact.Compactness.HasLimit.exists_radii`: the radii.
* `KnotContact.Compactness.HasLimit.exists_isCluster`: clusters in the small half discs.
-/

open Set Filter Topology MeasureTheory Metric Bornology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  [Fintype κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι} {δ : ℝ} {T' : Target} {w : ℂ → Phase} {Z : Finset ℝ} {f : κ → ℝ}

namespace HasLimit

/-- The actions of half circles converge uniformly on compact sets of radii. -/
theorem eventually_halfAction (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {a : ℝ} {I : Set ℝ} (hI : IsCompact I)
    (hI0 : ∀ τ ∈ I, 0 < τ) (ha : ∀ τ ∈ I, ∀ b ∈ Z, |b - a| ≠ τ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ τ ∈ I, |(T n).halfAction (u n) a τ - T'.halfAction w a τ| ≤ η := by
  refine eventually_forall_of_isCompact
    (p := fun n τ => |(T n).halfAction (u n) a τ - T'.halfAction w a τ| ≤ η) hI fun τ hτ => ?_
  obtain ⟨D, hDo, hD, hDZ, hev⟩ := hl.exists_isOpen (isCompact_sphere _ _)
    (sphere_subset_offPoints (ha τ hτ))
  have key : ∀ {T : ℕ → Target} {u : ℕ → ℂ → Phase}, (∀ n, T n ∈ 𝒯) → TendstoTarget T T' →
      TendstoSmoothlyOn upperHalf D u w →
      (∀ᶠ n in atTop, IsBoundedCurve (T n) L R upperHalf D (u n)) →
      ∀ {τ' : ℕ → ℝ}, Tendsto τ' atTop (𝓝 τ) →
        Tendsto (fun n => (T n).halfAction (u n) a (τ' n)) atTop (𝓝 (T'.halfAction w a τ)) := by
    intro T u hT hTT' hu hev τ' hτ'
    exact hu.tendsto_halfAction
      (hl.isBoundedCurve_limit.contDiffOn.mono (inter_subset_inter_left _ hDZ))
      (hl.isBoundedCurve_limit.mapsTo.mono_left (inter_subset_inter_left _ hDZ))
      (hev.mono fun n hn => ⟨hn.contDiffOn, hn.mapsTo⟩) hDo hTT'
      (h.isFamily.contDiffOn_weight _ hl.mem_target)
      (fun n => h.isFamily.contDiffOn_weight _ (hT n)) tendsto_const_nhds hτ' (hI0 τ hτ)
      fun z _ hz => hD (mem_sphere_iff_norm.2 hz)
  have h1 : Tendsto (fun y : ℕ × ℝ => (T y.1).halfAction (u y.1) a y.2) (atTop ×ˢ 𝓝[I] τ)
      (𝓝 (T'.halfAction w a τ)) := tendsto_of_seq_tendsto fun y hy => by
    obtain ⟨hy1, hy2⟩ := tendsto_prod_iff'.1 hy
    exact key (fun k => hl.mem _) ⟨hl.tendsto_target.1.comp hy1, hl.tendsto_target.2.comp hy1⟩
      ((hl.tendsto.mono hDZ).comp hy1) ((hy1.eventually hev).mono fun n hn => hn.1)
      (tendsto_nhds_of_tendsto_nhdsWithin hy2)
  have h2 : Tendsto (fun y : ℕ × ℝ => T'.halfAction w a y.2) (atTop ×ˢ 𝓝[I] τ)
      (𝓝 (T'.halfAction w a τ)) := tendsto_of_seq_tendsto fun y hy =>
    key (fun _ => hl.mem_target) ⟨tendstoSmoothlyOn_const _ _ _, tendstoSmoothlyOn_const _ _ _⟩
      (tendstoSmoothlyOn_const _ _ _) (Eventually.of_forall fun _ =>
        hl.isBoundedCurve_limit.mono hDo hDZ)
      (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_prod_iff'.1 hy).2)
  have h3 := (h1.sub h2).abs
  rw [sub_self, abs_zero] at h3
  exact h3.eventually_le_const hη

/-- Short lengths are no distances between points of `Z`. -/
theorem exists_forall_ne_abs_sub (Z : Finset ℝ) :
    ∃ q > 0, ∀ a ∈ Z, ∀ b ∈ Z, ∀ τ, 0 < τ → τ < q → |b - a| ≠ τ := by
  obtain ⟨q, hq, hqZ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    ((Filter.eventually_all_finset Z).2 fun a _ => eventually_off_points Z a)
  exact ⟨q, hq, fun a ha b hb τ h1 h2 => hqZ ⟨h1, h2⟩ a ha b hb⟩

/-- **Radii of half discs about the points of `Z`** that tend to zero so slowly that the curves
converge uniformly outside, also if the half discs are made smaller by a constant factor. -/
theorem exists_radii (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {D : ℕ → Set ℂ}
    (htop : ∀ τ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ∈ D n →
      (∀ a ∈ Z, τ ≤ ‖z - a‖) → relDist (u n z) (w z) ≤ η) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ i Λ, ∀ᶠ n in atTop, Λ * (|p n i - f i| + r n i) ≤ t n) ∧
      ∀ Λ ≥ 1, ∀ η > 0, ∀ᶠ n in atTop, (∀ z ∈ upperHalf, z ∈ D n →
        (∀ a ∈ Z, t n / Λ ≤ ‖z - a‖) → relDist (u n z) (w z) ≤ η) ∧
        ∀ a ∈ Z, ∀ τ ∈ Icc (t n / Λ) (Λ * t n),
          |(T n).halfAction (u n) a τ - T'.halfAction w a τ| ≤ η := by
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨q, hq, hqZ⟩ := exists_forall_ne_abs_sub Z
  obtain ⟨t, ht⟩ := Topology.exists_seq_forall_eventually
    (Q := fun m n (t : {t : ℝ // 0 < t}) => (t : ℝ) ≤ 1 / (m + 1) ∧
      (∀ i, (m + 1) * (|p n i - f i| + r n i) ≤ t) ∧ (∀ z ∈ upperHalf, z ∈ D n →
        (∀ a ∈ Z, (t : ℝ) / (m + 1) ≤ ‖z - a‖) → relDist (u n z) (w z) ≤ 1 / (m + 1)) ∧
        ∀ a ∈ Z, ∀ τ ∈ Icc ((t : ℝ) / (m + 1)) ((m + 1) * t),
          |(T n).halfAction (u n) a τ - T'.halfAction w a τ| ≤ 1 / (m + 1))
    (fun m m' n t hm ⟨h1, h2, h3, h4⟩ => by
      have hm0 : (0 : ℝ) < m + 1 := by positivity
      have hm' : (m : ℝ) + 1 ≤ m' + 1 := by exact_mod_cast Nat.succ_le_succ hm
      have h5 := one_div_le_one_div_of_le hm0 hm'
      have h6 := div_le_div_of_nonneg_left t.2.le hm0 hm'
      refine ⟨h1.trans h5, fun i => (mul_le_mul_of_nonneg_right hm' (add_nonneg (abs_nonneg _)
        (hl.size_pos n i).le)).trans (h2 i), fun z hz hzx hza =>
          (h3 z hz hzx fun a ha => h6.trans (hza a ha)).trans h5, fun a ha τ hτ =>
          (h4 a ha τ ⟨h6.trans hτ.1, hτ.2.trans ?_⟩).trans h5⟩
      exact mul_le_mul_of_nonneg_right hm' t.2.le)
    fun m => by
      have hm0 : (0 : ℝ) < m + 1 := by positivity
      have hm1 : (1 : ℝ) ≤ m + 1 := by simp
      set τ₀ : ℝ := min (1 / (m + 1)) (q / (2 * (m + 1))) with hτ₀
      have hτ : 0 < τ₀ := by positivity
      have hτq : (m + 1) * τ₀ < q := by
        have h1 := (le_div_iff₀ (by positivity)).1
          (min_le_right (1 / ((m : ℝ) + 1)) (q / (2 * (m + 1))))
        linarith
      filter_upwards [eventually_all.2 fun i => ((((hl.tendsto_centre i).sub_const (f i)).abs.add
        (hl.small i)).const_mul ((m : ℝ) + 1)).eventually_le_const (by simpa using hτ),
        htop (τ₀ / (m + 1)) (by positivity) (1 / (m + 1)) (by positivity),
        (Filter.eventually_all_finset Z).2 fun a ha => hl.eventually_halfAction h
          (isCompact_Icc (a := τ₀ / (m + 1)) (b := (m + 1) * τ₀)) (fun τ hτ' =>
            (by positivity : 0 < τ₀ / (m + 1)).trans_le hτ'.1) (fun τ hτ' b hb =>
            hqZ a ha b hb τ ((by positivity : 0 < τ₀ / (m + 1)).trans_le hτ'.1)
              (hτ'.2.trans_lt hτq)) (by positivity : (0 : ℝ) < 1 / (m + 1))] with n h1 h2 h3
      exact ⟨⟨τ₀, hτ⟩, min_le_left _ _, h1, h2, h3⟩
  have key : ∀ Λ : ℝ, ∀ η > 0, ∃ m : ℕ, Λ ≤ m + 1 ∧ 1 / ((m : ℝ) + 1) ≤ η := fun Λ η hη => by
    obtain ⟨m, hm⟩ := exists_nat_ge (max Λ (1 / η))
    refine ⟨m, by linarith [(le_max_left Λ (1 / η)).trans hm], ?_⟩
    rw [div_le_comm₀ (by positivity) hη]
    linarith [(le_max_right Λ (1 / η)).trans hm]
  refine ⟨fun n => t n, fun n => (t n).2, ?_, fun i Λ => ?_, fun Λ hΛ η hη => ?_⟩
  · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans (t n).2,
      fun a ha => ?_⟩
    obtain ⟨m, -, hm⟩ := key 0 _ (half_pos ha)
    exact (ht m).mono fun n hn => (hn.1.trans hm).trans_lt (half_lt_self ha)
  · obtain ⟨m, hm, -⟩ := key Λ 1 one_pos
    exact (ht m).mono fun n hn => (mul_le_mul_of_nonneg_right hm (add_nonneg (abs_nonneg _)
      (hl.size_pos n i).le)).trans (hn.2.1 i)
  · obtain ⟨m, hm, hm'⟩ := key Λ η hη
    refine (ht m).mono fun n hn => ?_
    have h1 := div_le_div_of_nonneg_left (t n).2.le (one_pos.trans_le hΛ) hm
    exact ⟨fun z hz hzx hza => (hn.2.2.1 z hz hzx fun a ha => h1.trans (hza a ha)).trans hm',
      fun a ha τ hτ => (hn.2.2.2 a ha τ ⟨h1.trans hτ.1, hτ.2.trans
        (mul_le_mul_of_nonneg_right hm (t n).2.le)⟩).trans hm'⟩

/-- **Clusters at the points of `Z`.**  In half discs whose radii tend to zero slowly the curves are
again clusters, and outside they converge uniformly to the limit. -/
theorem exists_isCluster (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) {D : ℕ → Set ℂ}
    (hD : ∀ a ∈ Z, ∀ᶠ n in atTop, closedBall (a : ℂ) 1 ⊆ D n)
    (htop : ∀ τ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ∈ D n →
      (∀ a ∈ Z, τ ≤ ‖z - a‖) → relDist (u n z) (w z) ≤ η) {e' : ℝ → ι}
    (he : ∀ a ∈ Z, Tendsto (T'.halfAction w a) (𝓝[>] 0) (𝓝 (V.action (e' a))) ∧ ∃ s : ℝ, 0 < s ∧
      Tendsto (fun z => relDist (w z) (scaleFibre s (V.map (e' a) (z - a))))
        (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0)) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ (∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ∈ D n →
      (∀ a ∈ Z, t n ≤ ‖z - a‖) → relDist (u n z) (w z) ≤ η) ∧
      ∀ a ∈ Z, IsCluster 𝒯 L R V (κ := {i // f i = a}) T u (fun _ => a) t (e' a)
        (fun n i => p n i) (fun n i => r n i) (fun i => e i) := by
  obtain ⟨t, ht, ht0, htp, hnear⟩ := hl.exists_radii h htop
  refine ⟨t, ht0, fun η hη => (hnear 1 le_rfl η hη).mono fun n hn => by simpa using hn.1,
    fun a ha => ?_⟩
  obtain ⟨hact, s, hs, hws⟩ := he a ha
  have hsmall : ∀ Λ : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, Λ * t n < ε := fun Λ ε hε =>
    (by simpa using ht0.const_mul Λ : Tendsto (fun n => Λ * t n) atTop (𝓝 0)).eventually_lt_const hε
  have hin : ∀ᶠ n in atTop, |a| + |x n| + 1 < ρ n := by
    filter_upwards [hl.large (|a| + 2) (by linarith [abs_nonneg a])] with n hn
    nlinarith [abs_nonneg a, abs_nonneg (x n)]
  have hzx : ∀ (z : ℂ) n, ‖z - x n‖ ≤ ‖z - a‖ + |a| + |x n| := fun z n => by
    have h1 := norm_add₃_le (a := z - a) (b := (a : ℂ)) (c := -(x n : ℂ))
    rwa [sub_add_cancel, ← sub_eq_add_neg, norm_neg, Complex.norm_real, Complex.norm_real] at h1
  refine ⟨hl.mem, ht, fun n i => hl.size_pos n i, fun i Λ => ?_, fun i j hij =>
    hl.apart i j fun h1 => hij (Subtype.ext h1), fun Λ hΛ => ?_, fun Λ hΛ η hη => ?_,
    fun τ hτ => ?_, fun i => hl.ends i, fun i => hl.ends_action i⟩
  · have h1 := htp i Λ
    rwa [i.2] at h1
  · have h1 : ∀ᶠ n in atTop, ∀ i, f i ≠ a → |p n i - f i| + r n i + Λ * t n < |f i - a| := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : f i = a
      · exact Eventually.of_forall fun n h1 => (h1 hi).elim
      · filter_upwards [htp i 1, hsmall (1 + Λ) _ (abs_pos.2 (sub_ne_zero.2 hi))] with n h1 h2 _
        linarith
    filter_upwards [hl.isBoundedCurve Λ hΛ, h1, hin, hsmall Λ 1 one_pos] with n hn hn1 hn2 hn3
    refine hn.mono (isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall))
      fun z hz => ⟨?_, fun h2 => ?_⟩
    · have h2 := mem_ball_iff_norm.1 hz.1
      refine mem_ball_iff_norm.2 (lt_of_lt_of_le ?_ (le_mul_of_one_le_left (hl.radius_pos n).le hΛ))
      linarith [hzx z n]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      by_cases hia : f i = a
      · exact hz.2 (mem_iUnion.2 ⟨⟨i, hia⟩, hi⟩)
      · have h3 := norm_sub_le_norm_sub_add_norm_sub (p n i : ℂ) z a
        have h4 := abs_sub_le (f i) (p n i) a
        have h5 := mem_closedBall_iff_norm'.1 hi
        have h6 := mem_ball_iff_norm.1 hz.1
        have h7 : r n i / Λ ≤ r n i := div_le_self (hl.size_pos n i).le hΛ
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
        rw [abs_sub_comm (f i) (p n i)] at h4
        linarith [hn1 i hia]
  · have hη' : 0 < min 1 (η / 3) := by positivity
    obtain ⟨q, hq, hqw⟩ := (nhdsWithin_basis_ball (x := (a : ℂ))).eventually_iff.1
      (hws.eventually_le_const hη')
    have h1 : ∀ᶠ n in atTop, ∀ b ∈ Z, b ≠ a → t n / Λ + Λ * t n < |a - b| := by
      refine (Filter.eventually_all_finset Z).2 fun b _ => ?_
      obtain rfl | hb := eq_or_ne b a
      · exact Eventually.of_forall fun n h1 => (h1 rfl).elim
      · filter_upwards [hsmall (Λ⁻¹ + Λ) _ (abs_pos.2 (sub_ne_zero.2 hb.symm))] with n h1 _
        rwa [add_mul, inv_mul_eq_div] at h1
    filter_upwards [hnear Λ hΛ _ hη', h1, hD a ha, hsmall Λ 1 one_pos, hsmall Λ q hq]
      with n hn hn1 hn2 hn3 hn4
    refine ⟨s, hs, fun z hz hz1 hz2 => ?_⟩
    have hz0 : z ≠ a := fun h2 => by
      rw [h2, sub_self, norm_zero] at hz1
      exact hz1.not_gt (div_pos (ht n) (one_pos.trans_le hΛ))
    have hzb : ∀ b ∈ Z, t n / Λ ≤ ‖z - b‖ := fun b hb => by
      obtain rfl | hba := eq_or_ne b a
      · exact hz1
      · have h3 := norm_sub_le_norm_sub_add_norm_sub (a : ℂ) z b
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h3
        linarith [hn1 b hb hba]
    have hza : z - a ∈ upperHalf := by simpa [upperHalf] using hz
    have h2 := hn.1 z hz (hn2 (mem_closedBall_iff_norm.2 (hz2.trans hn3.le))) hzb
    have h3 := hqw ⟨mem_ball_iff_norm.2 (hz2.trans_lt hn4), hz, hz0⟩
    have hw0 : (w z).2 ≠ 0 := hl.isBoundedCurve_limit.mapsTo ⟨fun b hb hzb' => by
      have h4 := hzb b hb
      rw [hzb', sub_self, norm_zero] at h4
      exact h4.not_gt (div_pos (ht n) (one_pos.trans_le hΛ)), hz⟩
    have hV0 : (scaleFibre s (V.map (e' a) (z - a))).2 ≠ 0 :=
      smul_ne_zero hs.ne' (h.isSetting.map_snd_ne_zero (e' a) hza (sub_ne_zero.2 hz0))
    linarith [relDist_le_add hw0 hV0 h2 h3 (min_le_left _ _), min_le_right 1 (η / 3)]
  · have hΛ : 1 ≤ max τ τ⁻¹ := by
      obtain h1 | h1 := le_total 1 τ
      · exact h1.trans (le_max_left _ _)
      · exact ((one_le_inv₀ hτ).2 h1).trans (le_max_right _ _)
    have h1 : Tendsto (fun n => (T n).halfAction (u n) a (τ * t n) -
        T'.halfAction w a (τ * t n)) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hnear _ hΛ _ (half_pos hε)] with n hn
      rw [Real.dist_eq, sub_zero]
      refine (hn.2 a ha _ ⟨?_, ?_⟩).trans_lt (half_lt_self hε)
      · rw [div_le_iff₀ (one_pos.trans_le hΛ), mul_right_comm]
        refine le_mul_of_one_le_left (ht n).le ?_
        rw [← div_le_iff₀' hτ, one_div]
        exact le_max_right _ _
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (ht n).le
    have h2 : Tendsto (fun n => τ * t n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa using ht0.const_mul τ, Eventually.of_forall fun n => mul_pos hτ (ht n)⟩
    simpa using h1.add (hact.comp h2)

/-- The edges of these clusters. -/
theorem isSided (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w Z f) (hs : IsSided V u x ρ p r e)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (a : ℝ) :
    IsSided V (κ := {i // f i = a}) u (fun _ => a) t (fun n i => p n i) (fun n i => r n i)
      (fun i => e i) := by
  refine ⟨fun i hi j hj => Subtype.ext (hs.subsingleton hi hj), fun i hi => ?_⟩
  obtain ⟨L₀, L₁, h₀, h₁, hL, h⟩ := hs.sides i hi
  refine ⟨L₀, L₁, h₀, h₁, hL, ?_⟩
  have h1 : ∀ᶠ n in atTop, ∀ j, f j ≠ a → r n j + t n < |p n j - a| := eventually_all.2 fun j => by
    by_cases hj : f j = a
    · exact .of_forall fun n h0 => (h0 hj).elim
    have h2 := ((hl.tendsto_centre j).sub_const a).abs.sub ((hl.small j).add ht)
    rw [add_zero, sub_zero] at h2
    exact (h2.eventually_const_lt (abs_pos.2 (sub_ne_zero.2 hj))).mono fun n hn _ => by linarith
  filter_upwards [h, h1, ht.eventually_lt_const one_pos,
    hl.large (|a| + 1) (by linarith [abs_nonneg a])] with n hn hn1 hn2 hn3 b hb hr
  refine hn b ?_ fun j => ?_
  · have h2 := abs_sub_le b a (x n)
    have h3 := abs_sub a (x n)
    nlinarith [abs_nonneg a, abs_nonneg (x n)]
  · by_cases hj : f j = a
    · exact hr ⟨j, hj⟩
    · have h2 := abs_sub_le (p n j) b a
      rw [abs_sub_comm (p n j) b] at h2
      linarith [hn1 j hj]

end HasLimit

end KnotContact.Compactness
