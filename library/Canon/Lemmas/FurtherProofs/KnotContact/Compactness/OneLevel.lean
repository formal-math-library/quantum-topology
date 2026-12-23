/-
Convergence at all points of curves whose energy stays in compact parts of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LocalLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NeckMatching

/-!
# Convergence at all points

Curves that converge to a disc on compact parts of the open half plane converge at all points, the
punctures and infinity included, if no energy is lost.

## Main definitions

* `KnotContact.Compactness.IsLevel`: the hypotheses.

## Main results

* `KnotContact.Compactness.IsLevel.tendstoDisc`: convergence at all points.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : ℕ → Target}
  {T' : Target} {u : ℕ → ℂ → Phase} {w : ℂ → Phase}

/-- Uniform limits are limits in the relative distance, also at points that are close. -/
theorem exists_eventually_relDist_le {K : Set ℂ} (hK : IsCompact K) (hw : ContinuousOn w K)
    (hw' : MapsTo w K punctured) (huw : TendstoUniformlyOn u w atTop K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ∀ y ∈ K, ‖z - y‖ ≤ δ → relDist (u n z) (w y) ≤ ε := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun y => ‖(w y).2‖⁻¹)
    ((continuous_snd.comp_continuousOn hw).norm.inv₀ fun y hy => norm_ne_zero_iff.2 (hw' hy))
  have hM' : 0 < 1 + |M| := by positivity
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hw) (ε / (2 * (1 + |M|))) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 huw (ε / (2 * (1 + |M|))) (by positivity)]
    with n hn z hz y hy hzy
  have h2 : ‖u n z - w y‖ ≤ ε / (1 + |M|) := by
    have h3 := dist_triangle (u n z) (w z) (w y)
    have h4 := hn z hz
    have h5 := h1 z hz y hy (by rwa [dist_eq_norm])
    rw [dist_comm] at h4
    rw [dist_eq_norm] at h3
    calc ‖u n z - w y‖ ≤ ε / (2 * (1 + |M|)) + ε / (2 * (1 + |M|)) := h3.trans (add_le_add h4.le h5)
      _ = ε / (1 + |M|) := by field_simp; ring
  have h3 : ‖(w y).2‖⁻¹ ≤ |M| := by
    simpa using (hM y hy).trans (le_abs_self M)
  calc relDist (u n z) (w y) ≤ ‖u n z - w y‖ + |M| * ‖u n z - w y‖ :=
        add_le_add (norm_fst_le (u n z - w y)) (mul_le_mul h3 (_root_.norm_snd_le (u n z - w y))
          (norm_nonneg _) (abs_nonneg _))
    _ = (1 + |M|) * ‖u n z - w y‖ := by ring
    _ ≤ (1 + |M|) * (ε / (1 + |M|)) := by gcongr
    _ = ε := by field_simp

theorem isCompact_halfAnnulus (x : ℂ) (r r' : ℝ) :
    IsCompact {z | z ∈ upperHalf ∧ r ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ r'} :=
  (isCompact_closedBall x r').of_isClosed_subset (isClosed_upperHalf.and
    ((isClosed_le continuous_const (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const)))
      fun _ hz => mem_closedBall_iff_norm.2 hz.2.2

theorem exists_forall_le_of_injective [Finite κ] {b : κ → ℝ} (hb : Function.Injective b) :
    ∃ t > 0, ∀ i j, j ≠ i → 4 * t ≤ ‖(b j : ℂ) - b i‖ := by
  obtain ⟨t, ht, h1⟩ := Pi.exists_forall_pos_add_lt
    (x := fun _ : {p : κ × κ // p.2 ≠ p.1} => (0 : ℝ)) (y := fun p => ‖(b p.1.2 : ℂ) - b p.1.1‖)
    fun p =>
      norm_pos_iff.2 (sub_ne_zero.2 fun h => p.2 (hb (Complex.ofReal_injective h)))
  exact ⟨t / 4, by positivity, fun i j hij => by linarith [h1 ⟨(i, j), hij⟩]⟩

/-- The half plane up to the distance `Λ / δ n` from the origin, without half discs about the points
`q n i` whose radii are `r n i / Λ`. -/
def levelDomain (q r : ℕ → κ → ℝ) (δ : ℕ → ℝ) (Λ : ℝ) (n : ℕ) : Set ℂ :=
  {z | δ n * ‖z‖ < Λ ∧ ∀ i, z ≠ q n i ∧ r n i < Λ * ‖z - q n i‖}

/-- In the open half plane the curves `u n` converge to the disc `w` with the punctures `b i`, and
compact parts of it carry their energy.  They are defined off small half discs about points `q n i`
that tend to the punctures, up to a large distance from the origin. -/
structure IsLevel (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (T : ℕ → Target)
    (u : ℕ → ℂ → Phase) (q r : ℕ → κ → ℝ) (δ : ℕ → ℝ) (T' : Target) (b : κ → ℝ) (c : ι) (e : κ → ι)
    (w : ℂ → Phase) : Prop where
  mem : ∀ n, T n ∈ 𝒯
  mem_limit : T' ∈ 𝒯
  tendsto_target : TendstoTarget T T'
  isEndDisc : IsEndDisc T' L R V b c e w
  tendsto_point : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (b i))
  tendsto_size : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 0)
  tendsto_outer : Tendsto δ atTop (𝓝 0)
  outer_nonneg : ∀ n, 0 ≤ δ n
  isBoundedCurve : ∀ Λ ≥ 1, ∀ᶠ n in atTop,
    IsBoundedCurve (T n) L R upperHalf (levelDomain q r δ Λ n) (u n)
  energy_le : ∃ E : ℝ, ∀ᶠ n in atTop,
    (T n).energy upperHalf (levelDomain q r δ 1 n) (u n) ≤ ENNReal.ofReal E
  energy_small : ∀ ε > 0, ∃ K ⊆ {z : ℂ | 0 < z.im}, IsCompact K ∧ ∀ Λ ≥ 1, ∀ᶠ n in atTop,
    (T n).energy upperHalf (levelDomain q r δ Λ n \ K) (u n) ≤ ENNReal.ofReal ε
  tendsto : ∀ z : ℂ, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z))

namespace IsLevel

variable {q r : ℕ → κ → ℝ} {δ : ℕ → ℝ} {b : κ → ℝ} {c : ι} {e : κ → ι}

theorem eventually_ball_subset [Finite κ] (h : IsLevel 𝒯 L R V T u q r δ T' b c e w) {x : ℂ} {d : ℝ}
    (hd : 0 < d) (hx : ∀ i, 2 * d ≤ ‖x - b i‖) :
    ∀ᶠ n in atTop, ball x d ⊆ levelDomain q r δ 1 n := by
  have h1 : ∀ᶠ n in atTop, ∀ i, |q n i - b i| < d / 2 ∧ r n i < d / 2 := by
    refine eventually_all.2 fun i => ?_
    have h2 := (h.tendsto_point i).sub_const (b i)
    rw [sub_self] at h2
    exact ((tendsto_zero_iff_abs_tendsto_zero _).1 h2 |>.eventually_lt_const (half_pos hd)).and
      ((h.tendsto_size i).eventually_lt_const (half_pos hd))
  have h2 : Tendsto (fun n => δ n * (‖x‖ + d)) atTop (𝓝 0) := by
    simpa using h.tendsto_outer.mul_const (‖x‖ + d)
  filter_upwards [h1, h2.eventually_lt_const one_pos] with n h1 h2 z hz
  have h3 := mem_ball_iff_norm.1 hz
  refine ⟨(mul_le_mul_of_nonneg_left ?_ (h.outer_nonneg n)).trans_lt h2, fun i => ?_⟩
  · have := norm_le_norm_add_norm_sub' z x
    linarith
  · have h4 : d / 2 < ‖z - q n i‖ := by
      have h5 : x - b i = -(z - x) + (z - q n i) + ((q n i - b i : ℝ) : ℂ) := by
        push_cast
        ring
      have h6 := hx i
      rw [h5] at h6
      have h7 := norm_add₃_le (a := -(z - x)) (b := z - q n i) (c := ((q n i - b i : ℝ) : ℂ))
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at h7
      linarith [(h1 i).1]
    refine ⟨fun hzq => ?_, ?_⟩
    · rw [hzq, sub_self, norm_zero] at h4
      linarith
    · rw [one_mul]
      exact (h1 i).2.trans h4

theorem exists_forall_le [Finite κ] {x : ℂ} (hx : ∀ i, x ≠ b i) :
    ∃ d > 0, ∀ i, 2 * d ≤ ‖x - b i‖ := by
  obtain ⟨d, hd, h1⟩ := Metric.isOpen_iff.1 (isOpen_forall_ne b) x hx
  refine ⟨d / 2, half_pos hd, fun i => le_of_not_gt fun hi => h1 (a := b i) ?_ i rfl⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  linarith

/-- The curves converge with all derivatives up to the real line, off the punctures. -/
theorem tendstoSmoothlyOn [Finite κ] (h : IsLevel 𝒯 L R V T u q r δ T' b c e w)
    (hS : IsSetting 𝒯 L R V) : TendstoSmoothlyOn upperHalf {z | ∀ i, z ≠ b i} u w := by
  obtain ⟨ℓ, hℓ, hℓ'⟩ := hS.exists_lt_abs_action
  obtain ⟨E, hE⟩ := h.energy_le
  obtain ⟨K, hK0, hK, hKE⟩ := h.energy_small ℓ hℓ
  refine hS.tendstoSmoothlyOn (ℓ := ℓ) (E := E) hℓ' (isOpen_forall_ne b)
    h.mem (fun x hx => ?_) h.isEndDisc.isBoundedCurve.contDiffOn.continuousOn
    h.isEndDisc.isBoundedCurve.mapsTo fun z _ hz => h.tendsto z hz
  obtain ⟨d, hd, hxd⟩ := exists_forall_le hx.1
  have h1 := h.eventually_ball_subset hd hxd
  rcases (show 0 ≤ x.im from hx.2).eq_or_lt with h0 | h0
  · obtain ⟨d', hd', h2⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x
      fun hxK => (hK0 hxK).ne h0
    have h3 : ball x (min d d') ⊆ ball x d := ball_subset_ball (min_le_left _ _)
    refine ⟨min d d', lt_min hd hd', ?_, Or.inl ?_⟩
    · filter_upwards [h1, h.isBoundedCurve 1 le_rfl] with n hn hn'
      exact hn'.mono isOpen_ball (h3.trans hn)
    · filter_upwards [h1, hKE 1 le_rfl] with n hn hn'
      refine (lintegral_mono_set (inter_subset_inter_left _ fun y hy => ?_)).trans hn'
      exact ⟨hn (h3 hy), h2 (ball_subset_ball (min_le_right _ _) hy)⟩
  · refine ⟨d, hd, ?_, Or.inr ⟨h0, ?_⟩⟩
    · filter_upwards [h1, h.isBoundedCurve 1 le_rfl] with n hn hn'
      exact hn'.mono isOpen_ball hn
    · filter_upwards [h1, hE] with n hn hn'
      exact (lintegral_mono_set (inter_subset_inter_left _ hn)).trans hn'

theorem eventually_subset [Finite κ] (h : IsLevel 𝒯 L R V T u q r δ T' b c e w) {K : Set ℂ}
    (hK : IsCompact K) (hKb : K ⊆ {z | ∀ i, z ≠ b i}) :
    ∀ᶠ n in atTop, K ⊆ levelDomain q r δ 1 n := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in atTop, s ⊆ levelDomain q r δ 1 n) (by simp)
    (fun s t hst ht => ht.mono fun n => hst.trans)
    (fun s t hs ht => (hs.and ht).mono fun n hn => union_subset hn.1 hn.2) fun x hx => ?_
  obtain ⟨d, hd, hxd⟩ := exists_forall_le (hKb hx)
  exact ⟨ball x d, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd), h.eventually_ball_subset hd hxd⟩

/-- The actions of half circles that avoid the punctures converge. -/
theorem tendsto_halfAction [Finite κ] (h : IsLevel 𝒯 L R V T u q r δ T' b c e w)
    (hS : IsSetting 𝒯 L R V) {x : ℕ → ℝ} {x₀ ρ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) (hρ : 0 < ρ)
    (hxρ : ∀ z ∈ upperHalf, ‖z - x₀‖ = ρ → ∀ i, z ≠ b i) :
    Tendsto (fun n => (T n).halfAction (u n) (x n) ρ) atTop (𝓝 (T'.halfAction w x₀ ρ)) := by
  have hc : IsCompact (sphere (x₀ : ℂ) ρ ∩ upperHalf) :=
    (isCompact_sphere _ _).inter_right isClosed_upperHalf
  obtain ⟨K, hK, hcK, hKb⟩ := exists_compact_between hc (isOpen_forall_ne b) fun z hz =>
    hxρ z hz.2 (mem_sphere_iff_norm.1 hz.1)
  have hsub : interior K ∩ upperHalf ⊆ {z : ℂ | ∀ i, z ≠ b i} ∩ upperHalf :=
    inter_subset_inter_left _ (interior_subset.trans hKb)
  refine ((h.tendstoSmoothlyOn hS).mono (interior_subset.trans hKb)).tendsto_halfAction
    (h.isEndDisc.isBoundedCurve.contDiffOn.mono hsub)
    (h.isEndDisc.isBoundedCurve.mapsTo.mono_left hsub) ?_ isOpen_interior h.tendsto_target
    (hS.isFamily.contDiffOn_weight _ h.mem_limit)
    (fun n => hS.isFamily.contDiffOn_weight _ (h.mem n)) hx tendsto_const_nhds hρ fun z hz hz' =>
      hcK ⟨mem_sphere_iff_norm.2 hz', hz⟩
  filter_upwards [h.eventually_subset hK hKb, h.isBoundedCurve 1 le_rfl] with n hn hn'
  have h1 := inter_subset_inter_left upperHalf (interior_subset.trans hn)
  exact ⟨hn'.contDiffOn.mono h1, hn'.mapsTo.mono_left h1⟩

/-- The curves are close to the disc on compact sets off the punctures, also at points that are
close. -/
theorem eventually_relDist_le [Finite κ] (h : IsLevel 𝒯 L R V T u q r δ T' b c e w)
    (hS : IsSetting 𝒯 L R V) {K : Set ℂ} (hK : IsCompact K)
    (hKb : K ⊆ {z | ∀ i, z ≠ b i} ∩ upperHalf) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ∀ y ∈ K, ‖z - y‖ ≤ d → relDist (u n z) (w y) ≤ ε :=
  exists_eventually_relDist_le hK (h.isEndDisc.isBoundedCurve.contDiffOn.continuousOn.mono hKb)
    (h.isEndDisc.isBoundedCurve.mapsTo.mono_left hKb)
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((h.tendstoSmoothlyOn hS).tendstoLocallyUniformlyOn.mono hKb)) hε

/-- The curves are close to the disc far from the origin. -/
theorem exists_relDist_le_infinity [Finite κ] (h : IsLevel 𝒯 L R V T u q r δ T' b c e w)
    (hS : IsSetting 𝒯 L R V) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, δ n * ‖z‖ ≤ 1 → ρ ≤ ‖z‖ →
      relDist (u n z) (w z) ≤ ε := by
  obtain ⟨ε₀, hε₀, Λ, hΛ, h1⟩ := hS.exists_relDist_le_of_near c hε
  obtain ⟨K, hK0, hK, hKE⟩ := h.energy_small ε₀ hε₀
  obtain ⟨-, Z, e', hZ, he, hw⟩ := id h.isEndDisc
  obtain ⟨s, hs, hws⟩ := hw.top
  obtain ⟨ρ₁, -, hρ₁⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
    (eventually_inf_principal.1 (hws.eventually_le_const hε₀))
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  obtain ⟨ρ, hρ, hρρ₁, hρM, hρb, hρa⟩ : ∃ ρ > 0, ρ₁ ≤ ρ ∧ Λ * M ≤ ρ ∧ (∀ i, Λ * (|b i| + 2) ≤ ρ) ∧
      |T'.halfAction w 0 ρ - V.action c| < ε₀ / 2 := by
    have h2 : ∀ᶠ ρ : ℝ in atTop, ∀ i, Λ * (|b i| + 2) ≤ ρ :=
      eventually_all.2 fun i => eventually_ge_atTop _
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 hw.top_action).eventually_lt_const
      (half_pos hε₀)
    exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop ρ₁).and ((eventually_ge_atTop _).and
      (h2.and h3)))).exists
  have hKρ : IsCompact {z : ℂ | z ∈ upperHalf ∧ ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * ρ} := by
    simpa using isCompact_halfAnnulus 0 ρ (2 * ρ)
  have hb1 : ∀ i, |b i| + 2 ≤ ρ / Λ := fun i => (le_div_iff₀' hΛ0).2 (hρb i)
  have hρb' : ∀ z : ℂ, ρ ≤ ‖z‖ → ∀ i, z ≠ b i := by
    rintro _ hz i rfl
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [hb1 i, div_le_self hρ.le hΛ]
  have h4 := h.tendsto_halfAction hS (tendsto_const_nhds (x := (0 : ℝ))) hρ fun z _ hz i =>
    hρb' z (by simpa using hz.ge) i
  obtain ⟨d, hd, h5⟩ := h.eventually_relDist_le hS hKρ (fun z hz => ⟨hρb' z hz.2.1, hz.1⟩) hε₀
  refine ⟨ρ, ?_⟩
  have h6 : ∀ᶠ n in atTop, ∀ i, |q n i| < |b i| + 1 ∧ r n i < 1 := eventually_all.2 fun i =>
    ((h.tendsto_point i).abs.eventually_lt_const (lt_add_one _)).and
      ((h.tendsto_size i).eventually_lt_const one_pos)
  have h7 : Tendsto (fun n => δ n * (2 * ρ)) atTop (𝓝 0) := by
    simpa using h.tendsto_outer.mul_const (2 * ρ)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 h4).eventually_lt_const (half_pos hε₀), h5,
    h6, h7.eventually_le_const one_pos, h.isBoundedCurve Λ hΛ, hKE Λ hΛ]
    with n h4 h5 h6 h7 h8 h9 z hz hz1 hz2
  have hsub : {y : ℂ | ρ / Λ < ‖y - (0 : ℝ)‖ ∧ ‖y - (0 : ℝ)‖ < Λ * max (2 * ρ) ‖z‖} ⊆
      levelDomain q r δ Λ n \ K := by
    rintro y ⟨hy1, hy2⟩
    rw [Complex.ofReal_zero, sub_zero] at hy1 hy2
    refine ⟨⟨?_, fun i => ?_⟩, fun hyK => ?_⟩
    · rcases (h.outer_nonneg n).eq_or_lt with h10 | h10
      · rwa [← h10, zero_mul]
      · refine (mul_lt_mul_of_pos_left hy2 h10).trans_le ?_
        rw [mul_left_comm]
        refine mul_le_of_le_one_right hΛ0.le ?_
        rw [mul_max_of_nonneg _ _ h10.le]
        exact max_le h7 hz1
    · have h10 : 1 < ‖y - q n i‖ := by
        have h11 := norm_sub_norm_le y (q n i)
        rw [Complex.norm_real, Real.norm_eq_abs] at h11
        linarith [hb1 i, (h6 i).1]
      refine ⟨fun hyq => ?_, ?_⟩
      · rw [hyq, sub_self, norm_zero] at h10
        linarith
      · nlinarith [(h6 i).2]
    · have h10 := hM y hyK
      have h11 := (le_div_iff₀' hΛ0).2 hρM
      linarith
  refine h1 (T n) (h.mem n) (u n) w 0 ρ (max (2 * ρ) ‖z‖) ρ s hρ le_rfl (le_max_left _ _) hs
    (h8.mono (isOpen_annulus _ _ _) (hsub.trans sdiff_subset)) ((lintegral_mono_set
      (inter_subset_inter_left _ hsub)).trans h9) ?_ ?_ ?_ z hz (by simpa using hz2) (by simp)
  · have h10 := abs_add_le ((T n).halfAction (u n) 0 ρ - T'.halfAction w 0 ρ)
      (T'.halfAction w 0 ρ - V.action c)
    rw [sub_add_sub_cancel] at h10
    rw [Real.norm_eq_abs] at h4
    linarith
  · intro y hy hy1 hy2
    rw [Complex.ofReal_zero, sub_zero] at hy1 ⊢
    refine ⟨h.isEndDisc.isBoundedCurve.mapsTo ⟨hρb' y hy1, hy⟩, hρ₁ (hρρ₁.trans hy1) hy⟩
  · intro y hy hy1 hy2
    rw [Complex.ofReal_zero, sub_zero] at hy1 hy2
    exact h5 y ⟨hy, hy1, hy2⟩ y ⟨hy, hy1, hy2⟩ (by simpa using hd.le)

/-- The curves are close to the disc near a puncture, after a translation. -/
theorem exists_relDist_le_puncture [Finite κ] (h : IsLevel 𝒯 L R V T u q r δ T' b c e w)
    (hS : IsSetting 𝒯 L R V) (i : κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ q n i → r n i ≤ ‖z - q n i‖ → ‖z - q n i‖ ≤ ρ →
      relDist (u n z) (w (z - q n i + b i)) ≤ ε := by
  obtain ⟨ε₀, hε₀, Λ, hΛ, h1⟩ := hS.exists_relDist_le_of_near (e i) hε
  obtain ⟨K, hK0, hK, hKE⟩ := h.energy_small ε₀ hε₀
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := id h.isEndDisc
  have hbZ : b i ∈ Z := Finset.mem_coe.1 (hZ ▸ mem_range_self i)
  obtain ⟨s, hs, hws⟩ := hw.ends (b i) hbZ
  rw [he i] at hws
  have hwa := hw.ends_action (b i) hbZ
  rw [he i] at hwa
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  -- distances from the puncture
  obtain ⟨d, hd, hbd⟩ : ∃ d > 0, ∀ j, j ≠ i → 4 * d ≤ ‖(b j : ℂ) - b i‖ := by
    obtain ⟨d, hd, h2⟩ := exists_forall_le (b := fun j : {j // j ≠ i} => b j) (x := b i)
      fun j hj => j.2 (hb (Complex.ofReal_injective hj)).symm
    refine ⟨d / 2, half_pos hd, fun j hj => ?_⟩
    rw [norm_sub_rev]
    linarith [h2 ⟨j, hj⟩]
  obtain ⟨d', hd', hKd⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (b i : ℂ) fun hiK =>
    (hK0 hiK).ne' (Complex.ofReal_im _)
  obtain ⟨ρ₁, hρ₁, hwρ⟩ : ∃ ρ₁ > 0, ∀ z ∈ upperHalf, z ≠ b i → ‖z - b i‖ < ρ₁ →
      relDist (w z) (scaleFibre s (V.map (e i) (z - b i))) ≤ ε₀ := by
    obtain ⟨ρ₁, hρ₁, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hws.eventually_le_const hε₀)
    exact ⟨ρ₁, hρ₁, fun z hz hzb hzρ => h2 ⟨mem_ball_iff_norm.2 hzρ, hz, hzb⟩⟩
  obtain ⟨ρ, hρ, hρρ₁, hρd, hρd', hρa⟩ : ∃ ρ > 0, 2 * ρ < ρ₁ ∧ Λ * (2 * ρ) < d ∧
      Λ * (2 * ρ) < d' / 2 ∧ |T'.halfAction w (b i) ρ - V.action (e i)| < ε₀ / 2 := by
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hwa).eventually_lt_const (half_pos hε₀)
    have h3 : Ioo 0 (min (ρ₁ / 2) (min (d / (2 * Λ)) (d' / (4 * Λ)))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨ρ, h2, hρ, hρ'⟩ := (h2.and h3).exists
    simp only [lt_min_iff, lt_div_iff₀ (show 0 < 2 * Λ by positivity),
      lt_div_iff₀ (show 0 < 4 * Λ by positivity)] at hρ'
    exact ⟨ρ, hρ, by linarith, by linarith, by linarith, h2⟩
  have h2ρ : 2 * ρ ≤ Λ * (2 * ρ) := le_mul_of_one_le_left (by positivity) hΛ
  have hKρ : IsCompact {z : ℂ | z ∈ upperHalf ∧ ρ / 2 ≤ ‖z - b i‖ ∧ ‖z - b i‖ ≤ 3 * ρ} :=
    isCompact_halfAnnulus _ _ _
  have hρb : ∀ z : ℂ, 0 < ‖z - b i‖ → ‖z - b i‖ ≤ 3 * ρ → ∀ j, z ≠ b j := by
    rintro _ hz hz' j rfl
    rcases eq_or_ne j i with rfl | hj
    · rw [sub_self, norm_zero] at hz
      exact hz.false
    · linarith [hbd j hj]
  have h4 := h.tendsto_halfAction hS (h.tendsto_point i) hρ fun z _ hz j =>
    hρb z (by linarith) (by linarith) j
  obtain ⟨d₂, hd₂, h5⟩ := h.eventually_relDist_le hS hKρ
    (fun z hz => ⟨hρb z ((half_pos hρ).trans_le hz.2.1) hz.2.2, hz.1⟩) hε₀
  refine ⟨ρ, hρ, ?_⟩
  have h6 : ∀ᶠ n in atTop, ∀ j, ‖q n j - b j‖ < min (d / 2) (min (d' / 2) (min (ρ / 2) d₂)) ∧
      r n j < d := eventually_all.2 fun j => by
    have h7 := tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto_point j)
    exact (h7.eventually_lt_const (by positivity)).and ((h.tendsto_size j).eventually_lt_const hd)
  have h7 : Tendsto (fun n => δ n * (|b i| + 2 * d)) atTop (𝓝 0) := by
    simpa using h.tendsto_outer.mul_const (|b i| + 2 * d)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 h4).eventually_lt_const (half_pos hε₀), h5,
    h6, h7.eventually_lt_const one_pos, h.isBoundedCurve Λ hΛ, hKE Λ hΛ]
    with n h4 h5 h6 h7 h8 h9 z hz hzq hz1 hz2
  have hz0 : 0 < ‖z - q n i‖ := norm_pos_iff.2 (sub_ne_zero.2 hzq)
  have hqb : ∀ j, ‖(q n j : ℂ) - b j‖ < min (d / 2) (min (d' / 2) (min (ρ / 2) d₂)) := fun j => by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact (h6 j).1
  simp only [lt_min_iff] at hqb
  have hsub : {y : ℂ | ‖z - q n i‖ / Λ < ‖y - q n i‖ ∧ ‖y - q n i‖ < Λ * (2 * ρ)} ⊆
      levelDomain q r δ Λ n \ K := by
    rintro y ⟨hy1, hy2⟩
    have hyb : ‖y - b i‖ < Λ * (2 * ρ) + ‖(q n i : ℂ) - b i‖ :=
      (norm_sub_le_norm_sub_add_norm_sub y (q n i) (b i)).trans_lt (by linarith)
    refine ⟨⟨?_, fun j => ?_⟩, fun hyK => hKd (mem_ball_iff_norm.2 ?_) hyK⟩
    · refine (mul_le_mul_of_nonneg_left ?_ (h.outer_nonneg n)).trans_lt (h7.trans_le hΛ)
      have h10 := norm_le_norm_add_norm_sub' y (b i)
      rw [Complex.norm_real, Real.norm_eq_abs] at h10
      linarith [(hqb i).1]
    · rcases eq_or_ne j i with rfl | hj
      · refine ⟨fun hyq => ?_, hz1.trans_lt ((div_lt_iff₀' hΛ0).1 hy1)⟩
        rw [hyq, sub_self, norm_zero] at hy1
        exact (div_pos hz0 hΛ0).not_gt hy1
      · have h10 : d < ‖y - q n j‖ := by
          have h11 := hbd j hj
          have h12 := norm_sub_le_norm_sub_add_norm_sub (b j : ℂ) y (b i)
          have h13 := norm_sub_le_norm_sub_add_norm_sub y (q n j : ℂ) (b j)
          rw [norm_sub_rev (b j : ℂ) y] at h12
          linarith [(hqb i).1, (hqb j).1]
        refine ⟨fun hyq => ?_, ((h6 j).2.trans h10).trans_le
          (le_mul_of_one_le_left (norm_nonneg _) hΛ)⟩
        rw [hyq, sub_self, norm_zero] at h10
        linarith
    · linarith [(hqb i).2.1]
  refine h1 (T n) (h.mem n) (u n) (fun z => w (z - q n i + b i)) (q n i) ‖z - q n i‖ (2 * ρ) ρ s
    hz0 hz2 le_rfl hs (h8.mono (isOpen_annulus _ _ _) (hsub.trans sdiff_subset))
    ((lintegral_mono_set (inter_subset_inter_left _ hsub)).trans h9) ?_ ?_ ?_ z hz le_rfl
    (by linarith)
  · have h10 := abs_add_le ((T n).halfAction (u n) (q n i) ρ - T'.halfAction w (b i) ρ)
      (T'.halfAction w (b i) ρ - V.action (e i))
    rw [sub_add_sub_cancel] at h10
    rw [Real.norm_eq_abs] at h4
    linarith
  · intro y hy hy1 hy2
    have hy' : y - q n i + b i ∈ upperHalf := by simpa [upperHalf] using hy
    have hyb : ‖y - q n i + b i - b i‖ = ‖y - q n i‖ := by rw [add_sub_cancel_right]
    refine ⟨h.isEndDisc.isBoundedCurve.mapsTo
      ⟨hρb _ (hyb ▸ hz0.trans_le hy1) (by linarith), hy'⟩, ?_⟩
    have h10 := hwρ _ hy' (fun h => ?_) (by linarith)
    · rwa [add_sub_cancel_right] at h10
    · rw [h, sub_self, norm_zero] at hyb
      linarith
  · intro y hy hy1 hy2
    have h10 := norm_sub_le_norm_sub_add_norm_sub y (q n i) (b i)
    have h11 := norm_sub_le_norm_sub_add_norm_sub y (b i) (q n i)
    rw [norm_sub_rev (b i : ℂ)] at h11
    have h12 := hqb i
    refine h5 y ⟨hy, by linarith, by linarith⟩ _ ⟨by simpa [upperHalf] using hy, ?_, ?_⟩ ?_
    · rw [add_sub_cancel_right]
      linarith
    · rw [add_sub_cancel_right]
      linarith
    · rw [show y - (y - q n i + b i) = q n i - b i by ring]
      exact h12.2.2.2.le

/-- **Convergence at all points.**  Curves that converge to a disc in the open half plane without a
loss of energy converge to it at all points. -/
theorem tendstoDisc [Finite κ] (h : IsLevel 𝒯 L R V T u q r δ T' b c e w)
    (hS : IsSetting 𝒯 L R V) :
    TendstoDisc (fun n => {z | z ∈ upperHalf ∧ δ n * ‖z‖ ≤ 1 ∧
      ∀ i, z ≠ q n i ∧ r n i ≤ ‖z - q n i‖}) q u b w where
  tendsto_point := h.tendsto_point
  near t ht ε hε := by
    obtain ⟨ρ, h1⟩ := h.exists_relDist_le_infinity hS hε
    have hK : IsCompact {z : ℂ | z ∈ upperHalf ∧ ‖z‖ ≤ ρ ∧ ∀ i, t ≤ ‖z - b i‖} := by
      refine (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset (isClosed_upperHalf.and
        ((isClosed_le continuous_norm continuous_const).and ?_)) fun z hz =>
          mem_closedBall_zero_iff.2 hz.2.1
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    have hKb : {z : ℂ | z ∈ upperHalf ∧ ‖z‖ ≤ ρ ∧ ∀ i, t ≤ ‖z - b i‖} ⊆
        {z | ∀ i, z ≠ b i} ∩ upperHalf := fun z hz => ⟨fun i hi => by
      have := hz.2.2 i
      rw [hi, sub_self, norm_zero] at this
      exact this.not_gt ht, hz.1⟩
    obtain ⟨d, hd, h2⟩ := h.eventually_relDist_le hS hK hKb hε
    filter_upwards [h1, h2] with n h1 h2 z hz hzb
    rcases le_total ρ ‖z‖ with hρ | hρ
    · exact h1 z hz.1 hz.2.1 hρ
    · exact h2 z ⟨hz.1, hρ, hzb⟩ z ⟨hz.1, hρ, hzb⟩ (by simpa using hd.le)
  near_point := by
    obtain ⟨t, ht, htb⟩ := exists_forall_le_of_injective h.isEndDisc.1
    refine ⟨t, ht, fun ε hε => eventually_all.2 fun i => ?_⟩
    obtain ⟨ρ, hρ, h1⟩ := h.exists_relDist_le_puncture hS i hε
    have hK : IsCompact {z : ℂ | z ∈ upperHalf ∧ ρ / 2 ≤ ‖z - b i‖ ∧ ‖z - b i‖ ≤ 2 * t} :=
      isCompact_halfAnnulus _ _ _
    have hKb : {z : ℂ | z ∈ upperHalf ∧ ρ / 2 ≤ ‖z - b i‖ ∧ ‖z - b i‖ ≤ 2 * t} ⊆
        {z | ∀ i, z ≠ b i} ∩ upperHalf := fun z hz => ⟨fun j hj => by
      obtain ⟨-, h2, h3⟩ := hz
      rw [hj] at h2 h3
      rcases eq_or_ne j i with rfl | hji
      · rw [sub_self, norm_zero] at h2
        linarith
      · linarith [htb i j hji], hz.1⟩
    obtain ⟨d, hd, h2⟩ := h.eventually_relDist_le hS hK hKb hε
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto_point i)).eventually_lt_const
      (show 0 < min (ρ / 2) (min t d) by positivity)
    filter_upwards [h1, h2, h3] with n h1 h2 h3 z hz hzt
    rcases le_total ‖z - q n i‖ ρ with hzρ | hzρ
    · exact h1 z hz.1 (hz.2.2 i).1 (hz.2.2 i).2 hzρ
    · rw [← Complex.norm_real, Complex.ofReal_sub] at h3
      simp only [lt_min_iff] at h3
      have h10 := norm_sub_le_norm_sub_add_norm_sub z (q n i) (b i)
      have h11 := norm_sub_le_norm_sub_add_norm_sub z (b i) (q n i)
      rw [norm_sub_rev (b i : ℂ)] at h11
      refine h2 z ⟨hz.1, by linarith, by linarith⟩ _ ⟨by simpa [upperHalf] using hz.1, ?_, ?_⟩ ?_
      · rw [add_sub_cancel_right]
        linarith
      · rw [add_sub_cancel_right]
        linarith
      · rw [show z - (z - q n i + b i) = q n i - b i by ring]
        exact h3.2.2.le

end IsLevel

end KnotContact.Compactness
