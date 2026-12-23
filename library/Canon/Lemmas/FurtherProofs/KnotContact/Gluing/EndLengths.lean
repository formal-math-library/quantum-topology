/-
The ends of discs: lengths of covectors and rates of convergence.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Join
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Necks
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Stretch

/-!
# The ends of discs

At its ends a disc tends to translates of cylinders.  The covectors of a cylinder grow or shrink
like a power of the distance, and so do those of the disc.

## Main results

* `KnotContact.Gluing.exists_forall_of_ends`: properties with one constant for all points.
* `KnotContact.Compactness.HasCylinderEnds.exists_le_norm`,
  `KnotContact.Compactness.HasCylinderEnds.exists_norm_le`: bounds for the covectors of a disc.
* `KnotContact.Gluing.HasRate.exists_end`, `KnotContact.Gluing.HasRate.exists_top`: rates of
  convergence.
-/

open Set Filter Topology Metric Bornology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders HasCylinderEnds relDist isClosed_upperHalf norm_snd_sub_le)

/-- What holds near each point of the half plane, near finitely many punctures and near infinity
holds everywhere, with one constant. -/
theorem exists_forall_of_ends {Z : Finset ℝ} {P : ℝ → ℂ → Prop}
    (hmono : ∀ m m' z, m' ≤ m → P m z → P m' z)
    (hreg : ∀ a ∈ upperHalf, (∀ b ∈ Z, a ≠ (b : ℂ)) → ∃ m > 0, ∀ᶠ z in 𝓝[upperHalf] a, P m z)
    (hend : ∀ a ∈ Z, ∃ m > 0, ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] a, P m z)
    (htop : ∃ m > 0, ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, P m z) :
    ∃ m > 0, ∀ z ∈ upperHalf, (∀ b ∈ Z, z ≠ (b : ℂ)) → P m z := by
  obtain ⟨m₀, hm₀, h0⟩ := htop
  obtain ⟨B, -, hB⟩ := ((hasBasis_cobounded_compl_closedBall (0 : ℂ)).inf_principal
    upperHalf).eventually_iff.1 h0
  have hK : IsCompact (closedBall (0 : ℂ) B ∩ upperHalf) :=
    (isCompact_closedBall 0 B).inter_right isClosed_upperHalf
  obtain ⟨m₁, hm₁, h1⟩ := hK.induction_on
    (p := fun s => ∃ m > 0, ∀ z ∈ s ∩ upperHalf, (∀ b ∈ Z, z ≠ (b : ℂ)) → P m z)
    ⟨1, one_pos, by simp⟩ (fun s t hst ⟨m, hm, h⟩ => ⟨m, hm, fun z hz => h z ⟨hst hz.1, hz.2⟩⟩)
    (fun s t ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => ⟨min m m', lt_min hm hm', fun z hz hzZ => hz.1.elim
      (fun hs => hmono _ _ _ (min_le_left _ _) (h z ⟨hs, hz.2⟩ hzZ))
      fun hs => hmono _ _ _ (min_le_right _ _) (h' z ⟨hs, hz.2⟩ hzZ)⟩) fun a ha => by
    by_cases haZ : ∀ b ∈ Z, a ≠ (b : ℂ)
    · obtain ⟨m, hm, h⟩ := hreg a ha.2 haZ
      exact ⟨_, nhdsWithin_mono _ inter_subset_right h, m, hm, fun z hz _ => hz.1⟩
    · push Not at haZ
      obtain ⟨b, hb, rfl⟩ := haZ
      obtain ⟨m, hm, h⟩ := hend b hb
      rw [eventually_nhdsWithin_iff] at h
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, m, hm, fun z hz hzZ => hz.1 ⟨hz.2, hzZ b hb⟩⟩
  refine ⟨min m₀ m₁, lt_min hm₀ hm₁, fun z hz hzZ => ?_⟩
  by_cases hzB : z ∈ closedBall (0 : ℂ) B
  · exact hmono _ _ _ (min_le_right _ _) (h1 z ⟨⟨hzB, hz⟩, hz⟩ hzZ)
  · exact hmono _ _ _ (min_le_left _ _) (hB ⟨hzB, hz⟩)

/-- The length of the covectors of a conic map. -/
theorem IsConicMap.exists_norm_bounds {L : Set Phase} {V : ℂ → Phase} {κ : ℝ}
    (h : IsConicMap L V κ) : ∃ m > 0, ∃ M > 0, ∀ z ∈ upperHalf, z ≠ 0 →
      m * ‖z‖ ^ κ ≤ ‖(V z).2‖ ∧ ‖(V z).2‖ ≤ M * ‖z‖ ^ κ := by
  have hK : IsCompact (sphere (0 : ℂ) 1 ∩ upperHalf) :=
    (isCompact_sphere 0 1).inter_right isClosed_upperHalf
  have hK0 : sphere (0 : ℂ) 1 ∩ upperHalf ⊆ upperHalf \ {0} := fun z hz =>
    ⟨hz.2, fun h => by simp [mem_singleton_iff.1 h] at hz⟩
  have hc : ContinuousOn (fun z => ‖(V z).2‖) (sphere (0 : ℂ) 1 ∩ upperHalf) :=
    (h.contDiffOn.continuousOn.mono hK0).snd.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨m, hm, hm'⟩ := hK.exists_forall_le' hc fun z hz =>
    norm_pos_iff.2 (h.fibre_ne_zero z hz.2 (hK0 hz).2)
  refine ⟨m, hm, max M 1, by positivity, fun z hz h0 => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hu : (‖z‖ : ℂ)⁻¹ * z ∈ sphere (0 : ℂ) 1 ∩ upperHalf := by
    constructor
    · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ hz0.ne']
    · change 0 ≤ ((‖z‖ : ℂ)⁻¹ * z).im
      rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
      exact mul_nonneg (inv_nonneg.2 hz0.le) hz
  have h1 := h.map_mul ‖z‖ hz0 _ hu.2 (hK0 hu).2
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hz0.ne')] at h1
  have h2 : ‖(V z).2‖ = ‖z‖ ^ κ * ‖(V ((‖z‖ : ℂ)⁻¹ * z)).2‖ := by
    rw [h1, scaleFibre, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h3 := hM _ hu
  rw [norm_norm] at h3
  rw [h2, mul_comm m, mul_comm (max M 1)]
  exact ⟨by gcongr; exact hm' _ hu, by gcongr; exact h3.trans (le_max_left _ _)⟩

/-- The length of the covectors of a map that tends to a translate of a conic one. -/
theorem IsConicMap.eventually_norm_bounds {L : Set Phase} {V w : ℂ → Phase} {κ s : ℝ} {l : Filter ℂ}
    {a : ℂ} (h : IsConicMap L V κ) (hs : 0 < s) (hl : ∀ᶠ z in l, z - a ∈ upperHalf ∧ z - a ≠ 0)
    (hlim : Tendsto (fun z => relDist (w z) (scaleFibre s (V (z - a)))) l (𝓝 0)) :
    ∃ m > 0, ∃ M > 0, ∀ᶠ z in l, m * ‖z - a‖ ^ κ ≤ ‖(w z).2‖ ∧ ‖(w z).2‖ ≤ M * ‖z - a‖ ^ κ := by
  obtain ⟨m, hm, M, hM, hV⟩ := h.exists_norm_bounds
  refine ⟨s / 2 * m, by positivity, 2 * s * M, by positivity, ?_⟩
  filter_upwards [hl, hlim.eventually_le_const one_half_pos] with z ⟨hz, hz0⟩ hd
  obtain ⟨h1, h2⟩ := hV _ hz hz0
  have h3 : (scaleFibre s (V (z - a))).2 ≠ 0 := smul_ne_zero hs.ne' (h.fibre_ne_zero _ hz hz0)
  have h4 := norm_snd_sub_le h3 (w z)
  have h5 : ‖(scaleFibre s (V (z - a))).2‖ = s * ‖(V (z - a)).2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le]
  have h6 := norm_sub_norm_le (w z).2 (scaleFibre s (V (z - a))).2
  have h7 := norm_sub_norm_le (scaleFibre s (V (z - a))).2 (w z).2
  rw [norm_sub_rev] at h7
  have h8 : relDist (w z) (scaleFibre s (V (z - a))) * ‖(scaleFibre s (V (z - a))).2‖ ≤
      1 / 2 * (s * ‖(V (z - a)).2‖) := by
    rw [h5]
    gcongr
  rw [h5] at h6 h7
  have h9 := mul_le_mul_of_nonneg_left h1 hs.le
  have h10 := mul_le_mul_of_nonneg_left h2 hs.le
  constructor
  · linarith
  · have := norm_nonneg (V (z - a)).2
    nlinarith

section Ends

variable {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν} {T : Target} {Z : Finset ℝ} {c : ν}
  {e : ℝ → ν} {w : ℂ → Phase} {κ : ν → ℝ}

theorem eventually_end_mem (a : ℝ) :
    ∀ᶠ z : ℂ in 𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ), z - a ∈ upperHalf ∧ z - (a : ℂ) ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  refine ⟨?_, sub_ne_zero.2 hz.2⟩
  have h1 : 0 ≤ z.im := hz.1
  simpa [upperHalf] using h1

theorem eventually_top_mem :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z - 0 ∈ upperHalf ∧ z - 0 ≠ 0 := by
  filter_upwards [mem_inf_of_right (mem_principal_self _),
    mem_inf_of_left (eventually_ne_cobounded (0 : ℂ))] with z hz hz0
  simpa using ⟨hz, hz0⟩

/-- The length of the covectors of a disc near a puncture. -/
theorem _root_.KnotContact.Compactness.HasCylinderEnds.norm_bounds_end
    (hw : HasCylinderEnds T L R V Z c e w) {a : ℝ} (ha : a ∈ Z)
    (hκ : IsConicMap L (V.map (e a)) (κ (e a))) :
    ∃ m > 0, ∃ M > 0, ∀ᶠ z : ℂ in 𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ),
      m * ‖z - a‖ ^ κ (e a) ≤ ‖(w z).2‖ ∧ ‖(w z).2‖ ≤ M * ‖z - a‖ ^ κ (e a) := by
  obtain ⟨s, hs, hlim⟩ := hw.ends a ha
  exact hκ.eventually_norm_bounds hs (eventually_end_mem a) hlim

/-- The length of the covectors of a disc near infinity. -/
theorem _root_.KnotContact.Compactness.HasCylinderEnds.norm_bounds_top
    (hw : HasCylinderEnds T L R V Z c e w) (hκ : IsConicMap L (V.map c) (κ c)) :
    ∃ m > 0, ∃ M > 0, ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf,
      m * ‖z‖ ^ κ c ≤ ‖(w z).2‖ ∧ ‖(w z).2‖ ≤ M * ‖z‖ ^ κ c := by
  obtain ⟨s, hs, hlim⟩ := hw.top
  simpa using hκ.eventually_norm_bounds (a := 0) hs eventually_top_mem (by simpa using hlim)

/-- The map is continuous near the points that are no punctures. -/
theorem eventually_norm_snd (hw : HasCylinderEnds T L R V Z c e w) {a : ℂ} (ha : a ∈ upperHalf)
    (haZ : ∀ b ∈ Z, a ≠ (b : ℂ)) :
    ∃ m > 0, ∃ M > 0, ∀ᶠ z in 𝓝[upperHalf] a, m ≤ ‖(w z).2‖ ∧ ‖(w z).2‖ ≤ M := by
  have h0 : 0 < ‖(w a).2‖ := norm_pos_iff.2 (hw.mapsTo ⟨haZ, ha⟩)
  have h1 : ContinuousWithinAt w upperHalf a :=
    (hw.contDiffOn.continuousOn a ⟨haZ, ha⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hw.isOpen.mem_nhds haZ)) self_mem_nhdsWithin)
  refine ⟨‖(w a).2‖ / 2, by positivity, 2 * ‖(w a).2‖, by positivity, ?_⟩
  filter_upwards [h1.snd.norm.eventually_const_lt (half_lt_self h0),
    h1.snd.norm.eventually_lt_const (by linarith : ‖(w a).2‖ < 2 * ‖(w a).2‖)] with z h2 h3
  exact ⟨h2.le, h3.le⟩

/-- **The covectors of a disc** are short near those punctures only where they tend to zero. -/
theorem _root_.KnotContact.Compactness.HasCylinderEnds.exists_le_norm
    (hw : HasCylinderEnds T L R V Z c e w) (hκ : ∀ i, IsConicMap L (V.map i) (κ i))
    (hc : 0 < κ c) : ∃ m > 0, ∀ z ∈ upperHalf, (∀ a ∈ Z, z ≠ (a : ℂ)) →
      m ≤ ‖(w z).2‖ ∨ ∃ a ∈ Z, 0 < κ (e a) ∧ m * ‖z - a‖ ^ κ (e a) ≤ ‖(w z).2‖ := by
  refine exists_forall_of_ends (fun m m' z hm h => ?_) (fun a ha haZ => ?_) (fun a ha => ?_) ?_
  · exact h.imp hm.trans fun ⟨a, ha, ha', h⟩ => ⟨a, ha, ha', h.trans' (by gcongr)⟩
  · obtain ⟨m, hm, _, _, h⟩ := eventually_norm_snd hw ha haZ
    exact ⟨m, hm, h.mono fun z hz => .inl hz.1⟩
  · obtain ⟨m, hm, _, _, h⟩ := hw.norm_bounds_end ha (hκ _)
    refine ⟨m, hm, ?_⟩
    obtain h0 | h0 := lt_or_ge 0 (κ (e a))
    · exact h.mono fun z hz => .inr ⟨a, ha, h0, hz.1⟩
    · filter_upwards [h, eventually_end_mem a,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) one_pos)] with z hz hz0 hz1
      refine .inl (le_trans ?_ hz.1)
      exact le_mul_of_one_le_right hm.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (norm_pos_iff.2 hz0.2) (mem_ball_iff_norm.1 hz1).le h0)
  · obtain ⟨m, hm, _, _, h⟩ := hw.norm_bounds_top (hκ _)
    refine ⟨m, hm, ?_⟩
    filter_upwards [h, mem_inf_of_left (eventually_cobounded_le_norm (1 : ℝ))] with z hz hz1
    exact .inl (hz.1.trans' (le_mul_of_one_le_right hm.le (Real.one_le_rpow hz1 hc.le)))

/-- **The covectors of a disc** are long near infinity only, if they tend to zero at all
punctures. -/
theorem _root_.KnotContact.Compactness.HasCylinderEnds.exists_norm_le
    (hw : HasCylinderEnds T L R V Z c e w) (hκ : ∀ i, IsConicMap L (V.map i) (κ i))
    (he : ∀ a ∈ Z, 0 < κ (e a)) : ∃ m > 0, ∀ z ∈ upperHalf, (∀ a ∈ Z, z ≠ (a : ℂ)) →
      m * ‖(w z).2‖ ≤ 1 ∨ m * ‖(w z).2‖ ≤ ‖z‖ ^ κ c := by
  refine exists_forall_of_ends (fun m m' z hm h => ?_) (fun a ha haZ => ?_) (fun a ha => ?_) ?_
  · exact h.imp (le_trans (by gcongr)) (le_trans (by gcongr))
  · obtain ⟨_, _, M, hM, h⟩ := eventually_norm_snd hw ha haZ
    exact ⟨M⁻¹, inv_pos.2 hM, h.mono fun z hz => .inl ((inv_mul_le_one₀ hM).2 hz.2)⟩
  · obtain ⟨_, _, M, hM, h⟩ := hw.norm_bounds_end ha (hκ _)
    refine ⟨M⁻¹, inv_pos.2 hM, ?_⟩
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) one_pos)] with z hz hz1
    refine .inl ((inv_mul_le_one₀ hM).2 (hz.2.trans ?_))
    exact mul_le_of_le_one_right hM.le (Real.rpow_le_one (norm_nonneg _)
      (mem_ball_iff_norm.1 hz1).le (he a ha).le)
  · obtain ⟨_, _, M, hM, h⟩ := hw.norm_bounds_top (hκ _)
    exact ⟨M⁻¹, inv_pos.2 hM, h.mono fun z hz => .inr ((inv_mul_le_iff₀ hM).2 hz.2)⟩

end Ends

section Rates

variable {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {ν : Type*} {V : Cylinders ν} {T : Target}

/-- The rate of convergence of a disc at a puncture. -/
theorem HasRate.exists_end (hr : HasRate 𝒯 L R V δ) (hT : T ∈ 𝒯) {Z : Finset ℝ} {c : ν} {e : ℝ → ν}
    {w : ℂ → Phase} (hw : HasCylinderEnds T L R V Z c e w) {a : ℝ} (ha : a ∈ Z) :
    ∃ s > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ z ∈ upperHalf, z ≠ a → ‖z - a‖ < r →
      jetDist ‖z - a‖ (fun y => scaleFibre s (V.map (e a) (y - a))) w z ≤ C * ‖z - a‖ ^ δ := by
  obtain ⟨s, hs, hlim⟩ := hw.ends a ha
  obtain ⟨ρ, hρ, hρZ⟩ : ∃ ρ > 0, ball (a : ℂ) ρ \ {(a : ℂ)} ⊆ {z | ∀ b ∈ Z, z ≠ (b : ℂ)} := by
    have h1 : ∀ᶠ z : ℂ in 𝓝 (a : ℂ), ∀ b ∈ Z.erase a, z ≠ (b : ℂ) :=
      (eventually_all_finset _).2 fun b hb => eventually_ne_nhds fun h =>
        Finset.ne_of_mem_erase hb (by exact_mod_cast h.symm)
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨ρ, hρ, fun z hz b hb h => by
      by_cases hba : b = a
      · exact hz.2 (by rw [h, hba]; rfl)
      · exact h2 z hz.1 b (Finset.mem_erase.2 ⟨hba, hb⟩) h⟩
  have h1 := (hr T hT (e a) w ρ s hρ hs).1 a
    (hw.toIsBoundedCurve.mono (isOpen_ball.sdiff isClosed_singleton) hρZ) hlim
  obtain ⟨C, hC⟩ := h1.bound
  obtain ⟨ρ', hρ', h2⟩ := Metric.mem_nhdsWithin_iff.1 hC
  refine ⟨s, hs, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hρ'] with r hr'
  filter_upwards [eventually_ge_atTop C] with C' hC' z hz hza hzr
  have h3 := h2 ⟨mem_ball_iff_norm.2 (hzr.trans hr'.2), hz, hza⟩
  rw [mem_ofPred_eq, Real.norm_of_nonneg (jetDist_nonneg (norm_nonneg _)),
    Real.norm_of_nonneg (by positivity)] at h3
  exact h3.trans (by gcongr)

/-- The rate of convergence of a disc at infinity. -/
theorem HasRate.exists_top (hr : HasRate 𝒯 L R V δ) (hT : T ∈ 𝒯) {Z : Finset ℝ} {c : ν} {e : ℝ → ν}
    {w : ℂ → Phase} (hw : HasCylinderEnds T L R V Z c e w) :
    ∃ s > 0, ∀ᶠ C in atTop, ∀ z ∈ upperHalf, C < ‖z‖ →
      jetDist ‖z‖ (fun y => scaleFibre s (V.map c y)) w z ≤ C * ‖z‖ ^ (-δ) := by
  obtain ⟨s, hs, hlim⟩ := hw.top
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ∀ a ∈ Z, |a| ≤ ρ :=
    ((eventually_all_finset Z).2 fun a _ => eventually_ge_atTop |a|).exists
  have h1 := (hr T hT c w (max ρ 1) s (by positivity) hs).2
    (hw.toIsBoundedCurve.mono isClosed_closedBall.isOpen_compl fun z hz a ha h => hz <| by
      rw [mem_closedBall_zero_iff, h, Complex.norm_real]
      exact (hρ a ha).trans (le_max_left _ _)) hlim
  obtain ⟨C, hC⟩ := h1.bound
  obtain ⟨B, -, hB⟩ := ((hasBasis_cobounded_compl_closedBall (0 : ℂ)).inf_principal
    upperHalf).eventually_iff.1 hC
  refine ⟨s, hs, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop B] with C' hC' hB' z hz hzC
  have h3 := hB ⟨fun h => (hB'.trans_lt hzC).not_ge (mem_closedBall_zero_iff.1 h), hz⟩
  rw [Real.norm_of_nonneg (jetDist_nonneg (norm_nonneg _)),
    Real.norm_of_nonneg (by positivity)] at h3
  exact h3.trans (by gcongr)

end Rates

end KnotContact.Gluing

end
