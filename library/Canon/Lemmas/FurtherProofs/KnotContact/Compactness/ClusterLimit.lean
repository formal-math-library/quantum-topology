/-
Limits of normalised clusters.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Necks
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NormalisedCluster
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Limits of normalised clusters

A normalised cluster has a subsequence that converges, off finitely many real points that keep some
mass, to a bounded curve.

## Main definitions

* `KnotContact.Compactness.offPoints Z`: the plane without finitely many real points.
* `KnotContact.Compactness.HasLimit`: normalised clusters that converge.

## Main results

* `KnotContact.Compactness.IsNormalised.exists_hasLimit`: subsequences converge.
-/

open Set Filter Topology MeasureTheory Metric

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  [Fintype κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι} {δ : ℝ} {T' : Target} {w : ℂ → Phase} {Z : Finset ℝ} {f : κ → ℝ}

/-- The plane without the points of `Z`. -/
def offPoints (Z : Finset ℝ) : Set ℂ :=
  {z | ∀ a ∈ Z, z ≠ (a : ℂ)}

theorem isOpen_offPoints (Z : Finset ℝ) : IsOpen (offPoints Z) := by
  have h1 : offPoints Z = ((fun a : ℝ => (a : ℂ)) '' Z)ᶜ := by
    ext z
    simp [offPoints, eq_comm]
  rw [h1]
  exact (Z.finite_toSet.image _).isClosed.isOpen_compl

theorem isPreconnected_offPoints (Z : Finset ℝ) : IsPreconnected (offPoints Z ∩ upperHalf) := by
  refine (convex_halfSpace_im_gt 0).isPreconnected.subset_closure (fun z hz => ⟨fun a _ h => ?_,
    (le_of_lt hz : 0 ≤ z.im)⟩) ?_
  · simp [h] at hz
  · rw [Complex.closure_setOfPred_lt_im]
    exact inter_subset_right

/-- A normalised cluster that converges to the bounded curve `w` for `T'`, off the limits of the
centres of the small half circles and other real points.  All of them keep some mass, except that of
a small end of negative action. -/
structure HasLimit (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (T : ℕ → Target)
    (u : ℕ → ℂ → Phase) (x ρ : ℕ → ℝ) (c : ι) (p r : ℕ → κ → ℝ) (e : κ → ι) (δ : ℝ) (T' : Target)
    (w : ℂ → Phase) (Z : Finset ℝ) (f : κ → ℝ) : Prop
    extends IsNormalised 𝒯 L R V T u x ρ c p r e δ where
  mem_target : T' ∈ 𝒯
  isBoundedCurve_limit : IsBoundedCurve T' L R upperHalf (offPoints Z) w
  tendsto_target : TendstoTarget T T'
  tendsto : TendstoSmoothlyOn upperHalf (offPoints Z) u w
  tendsto_centre : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (f i))
  mem_points : ∀ i, f i ∈ Z
  le_mass : ∀ a ∈ Z, (∀ i, V.action (e i) < 0 → f i ≠ a) → ∀ τ > 0, ∀ᶠ n in atTop,
    ENNReal.ofReal δ ≤ clusterMass V T u x ρ p r e n (ball (a : ℂ) τ)

/-- On bounded sets off the limits of the centres the curves are defined. -/
theorem IsNormalised.eventually_isBoundedCurve (hn : IsNormalised 𝒯 L R V T u x ρ c p r e δ)
    (hf : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (f i))) {D : Set ℂ} (hD : IsOpen D) {M ε : ℝ}
    (hM : ∀ z ∈ D, ‖z‖ ≤ M) (hε : 0 < ε) (hDf : ∀ z ∈ D, ∀ i, ε ≤ ‖z - f i‖) :
    ∀ᶠ n in atTop, IsBoundedCurve (T n) L R upperHalf D (u n) ∧
      D ⊆ ball (x n : ℂ) (ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i) := by
  have h1 : ∀ᶠ n in atTop, ∀ i, |p n i - f i| + r n i < ε := eventually_all.2 fun i => by
    have h2 := ((hf i).sub_const (f i)).abs.add (hn.small i)
    rw [sub_self, abs_zero, add_zero] at h2
    exact h2.eventually_lt_const hε
  filter_upwards [hn.isBoundedCurve 1 le_rfl, hn.large _ (le_max_left 1 M), h1] with n h2 h3 h4
  have h5 : D ⊆ ball (x n : ℂ) (ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i) := by
    refine fun z hz => ⟨?_, fun hz2 => ?_⟩
    · have h6 := (norm_sub_le z (x n)).trans (add_le_add_left (hM z hz) _)
      rw [Complex.norm_real, Real.norm_eq_abs] at h6
      rw [mem_ball_iff_norm]
      nlinarith [le_max_left 1 M, le_max_right 1 M, abs_nonneg (x n)]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz2
      rw [mem_closedBall_iff_norm] at hi
      have h6 := norm_add_le (z - p n i) ((p n i - f i : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_sub, sub_add_sub_cancel] at h6
      linarith [hDf z hz i, h4 i]
  exact ⟨h2.mono hD (by simpa using h5), h5⟩

theorem energy_le_clusterMass {n : ℕ} {s : Set ℂ} (hs : MeasurableSet s)
    (hs' : s ⊆ ball (x n : ℂ) (ρ n) \ ⋃ i, closedBall (p n i : ℂ) (r n i)) :
    (T n).energy upperHalf s (u n) ≤ clusterMass V T u x ρ p r e n s := by
  rw [clusterMass_apply hs, inter_eq_left.2 hs']
  exact le_self_add

/-- **Subsequences converge.** -/
theorem IsNormalised.exists_hasLimit (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hn : IsNormalised 𝒯 L R V T u x ρ c p r e δ) (hδ : IsGap V δ) :
    ∃ (φ : ℕ → ℕ) (T' : Target) (w : ℂ → Phase) (Z : Finset ℝ) (f : κ → ℝ), StrictMono φ ∧
      HasLimit 𝒯 L R V (fun n => T (φ n)) (fun n => u (φ n)) (fun n => x (φ n)) (fun n => ρ (φ n)) c
        (fun n => p (φ n)) (fun n => r (φ n)) e δ T' w Z f := by
  obtain ⟨h1, h2⟩ := hn.tendsto_mass h
  set μ := clusterMass V T u x ρ p r e with hμ
  set E := totalMass V c e + 1
  have hE : ∀ᶠ n in atTop, μ n univ ≤ ENNReal.ofReal E := by
    filter_upwards [h1, h2.eventually_lt_const (lt_add_one _)] with n hn1 hn2
    rw [← ENNReal.ofReal_toReal hn1]
    exact ENNReal.ofReal_le_ofReal hn2.le
  classical
  obtain ⟨φ₁, Z₀, hφ₁, hZ, hZ'⟩ := exists_subseq_measure_ball_lt (X := ℂ)
    (μ := fun n => if μ n univ ≤ ENNReal.ofReal E then μ n else 0) ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 hδ.1).ne' fun n => by
      split_ifs with h0
      exacts [h0, by simp]
  replace hZ : ∀ a ∈ Z₀, ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ μ (φ₁ n) (ball a r) :=
    fun a ha r hr => by
      filter_upwards [hZ a ha r hr, hφ₁.tendsto_atTop.eventually hE] with n hn1 hn2
      rwa [if_pos hn2] at hn1
  replace hZ' : ∀ a ∉ Z₀, ∃ r > 0, ∀ᶠ n in atTop, μ (φ₁ n) (ball a r) < ENNReal.ofReal δ :=
    fun a ha => (hZ' a ha).imp fun r hr => ⟨hr.1, by
      filter_upwards [hr.2, hφ₁.tendsto_atTop.eventually hE] with n hn1 hn2
      rwa [if_pos hn2] at hn1⟩
  have hp : ∀ᶠ n in atTop, p (φ₁ n) ∈ ball (0 : κ → ℝ) 1 := by
    filter_upwards [hφ₁.tendsto_atTop.eventually hn.abs_lt_one] with n hn1
    rw [mem_ball_zero_iff]
    exact (pi_norm_lt_iff one_pos).2 hn1
  obtain ⟨f, -, φ₂, hφ₂, hf⟩ := tendsto_subseq_of_frequently_bounded isBounded_ball hp.frequently
  replace hf := tendsto_pi_nhds.1 hf
  set Z : Finset ℝ := Z₀.preimage (fun a : ℝ => (a : ℂ)) Complex.ofReal_injective.injOn ∪
    Finset.univ.image f
  have hfZ : ∀ i, f i ∈ Z := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hn' := hn.comp (hφ₁.comp hφ₂)
  obtain ⟨C, hC⟩ := h.exists_gradientSize_le (ℓ := δ) (E := E) fun i => by
    linarith [hδ.2.1 i, hδ.1]
  have hgrad : ∀ z ∈ offPoints Z ∩ upperHalf, ∃ r > 0, ∃ G : ℝ, ∀ᶠ n in atTop,
      IsBoundedCurve (T (φ₁ (φ₂ n))) L R upperHalf (ball z r) (u (φ₁ (φ₂ n))) ∧
        ∀ y ∈ ball z r ∩ upperHalf, gradientSize upperHalf (u (φ₁ (φ₂ n))) y ≤ G := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨r₀, hr₀, hzf, hzμ⟩ : ∃ r₀ > 0, (∀ i, r₀ ≤ ‖z - f i‖) ∧ ∀ᶠ n in atTop,
        ∀ y ∈ ball z (r₀ / 4), μ (φ₁ (φ₂ n)) (ball y (r₀ / 4)) ≤ ENNReal.ofReal δ ∨
          r₀ / 4 ≤ y.im ∧ μ (φ₁ (φ₂ n)) (ball y (r₀ / 4)) ≤ ENNReal.ofReal E := by
      obtain hz0 | hz0 := (show 0 ≤ z.im from hz').eq_or_lt
      · have h3 : z = (z.re : ℂ) := Complex.ext rfl hz0.symm
        obtain ⟨r₁, hr₁, h4⟩ := hZ' z fun h4 =>
          hz z.re (Finset.mem_union_left _ (Finset.mem_preimage.2 (h3 ▸ h4))) h3
        obtain ⟨r₂, hr₂, h5⟩ := Metric.isOpen_iff.1 (isOpen_offPoints Z) z hz
        refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun i => (min_le_right _ _).trans (not_lt.1 fun h6 =>
          h5 (mem_ball_iff_norm'.2 h6) _ (hfZ i) rfl), ?_⟩
        filter_upwards [hφ₂.tendsto_atTop.eventually h4] with n hn1 y hy
        refine Or.inl ((measure_mono (ball_subset_ball' ?_)).trans hn1.le)
        linarith [mem_ball.1 hy, min_le_left r₁ r₂]
      · refine ⟨z.im, hz0, fun i => ?_, ?_⟩
        · have h3 := Complex.abs_im_le_norm (z - f i)
          rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
          exact (le_abs_self _).trans h3
        · filter_upwards [(hφ₁.comp hφ₂).tendsto_atTop.eventually hE] with n hn1 y hy
          refine Or.inr ⟨?_, (measure_mono (subset_univ _)).trans hn1⟩
          have h3 := (Complex.abs_im_le_norm (y - z)).trans_lt (mem_ball_iff_norm.1 hy)
          rw [Complex.sub_im] at h3
          linarith [(abs_lt.1 h3).1]
    have hcurve := hn'.eventually_isBoundedCurve hf (isOpen_ball : IsOpen (ball z (r₀ / 2)))
      (M := ‖z‖ + r₀ / 2) (fun y hy => by
        have h3 := norm_add_le (y - z) z
        rw [sub_add_cancel] at h3
        linarith [mem_ball_iff_norm.1 hy]) (half_pos hr₀) fun y hy i => by
        have h3 := norm_sub_le_norm_sub_add_norm_sub z y (f i)
        linarith [hzf i, mem_ball_iff_norm'.1 hy]
    refine ⟨r₀ / 4, by positivity, C / (r₀ / 4), ?_⟩
    filter_upwards [hzμ, hcurve, (hφ₁.comp hφ₂).tendsto_atTop.eventually hC] with n hn1 hn2 hn3
    refine ⟨hn2.1.mono isOpen_ball (ball_subset_ball (by linarith)), fun y hy => ?_⟩
    have h3 : ball y (r₀ / 4) ⊆ ball z (r₀ / 2) := ball_subset_ball' (by
      have := mem_ball.1 hy.1
      linarith)
    have h4 : (T (φ₁ (φ₂ n))).energy upperHalf (ball y (r₀ / 4)) (u (φ₁ (φ₂ n))) ≤
        μ (φ₁ (φ₂ n)) (ball y (r₀ / 4)) :=
      energy_le_clusterMass measurableSet_ball (h3.trans hn2.2)
    exact hn3 _ _ _ hy.2 (by positivity) (hn2.1.mono isOpen_ball h3)
      ((hn1 y hy.1).imp h4.trans fun h5 => ⟨h5.1, h4.trans h5.2⟩)
  have hR : ∀ z ∈ offPoints Z ∩ upperHalf, ∀ᶠ n in atTop, ‖(u (φ₁ (φ₂ n)) z).1‖ ≤ R := by
    intro z hz
    obtain ⟨r, hr, G, h3⟩ := hgrad z hz
    exact h3.mono fun n hn1 => hn1.1.norm_le z ⟨mem_ball_self hr, hz.2⟩
  have hI : Complex.I ∈ offPoints Z ∩ upperHalf :=
    ⟨fun a _ ha => by simpa using congrArg Complex.im ha, by simp [upperHalf]⟩
  have hK : ∀ᶠ n in atTop, u (φ₁ (φ₂ n)) Complex.I ∈
      closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1 := by
    filter_upwards [hR _ hI, hn'.norm_eq] with n hn1 hn2
    exact ⟨mem_closedBall_zero_iff.2 hn1, mem_sphere_zero_iff_norm.2 hn2⟩
  obtain ⟨T', hT', w, φ₃, hφ₃, hw, hTT', huw⟩ := h.isFamily.exists_subseq_isCurve h.isLagrangianCone
    (Or.inr rfl) (isOpen_offPoints Z) (isPreconnected_offPoints Z) (fun n => hn.mem (φ₁ (φ₂ n)))
    (fun z hz => by
      obtain ⟨r, hr, G, h3⟩ := hgrad z hz
      exact ⟨r, hr, G, h3.mono fun n hn1 => ⟨hn1.1.toIsCurve, hn1.2⟩⟩) hI
    ((isCompact_closedBall (0 : Space) R).prod (isCompact_sphere (0 : Space) 1))
    (fun y hy => norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hy.2]; exact one_ne_zero)) hK
  have hmass : ∀ a ∈ Z, (∀ i, V.action (e i) < 0 → f i ≠ a) → ∀ τ > 0, ∀ᶠ n in atTop,
      ENNReal.ofReal δ ≤ μ (φ₁ (φ₂ n)) (ball (a : ℂ) τ) := fun a ha hneg τ hτ => by
    obtain ha | ha := Finset.mem_union.1 ha
    · exact hφ₂.tendsto_atTop.eventually (hZ a (Finset.mem_preimage.1 ha) τ hτ)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    have h3 : Tendsto (fun n => ((p (φ₁ (φ₂ n)) i : ℝ) : ℂ)) atTop (𝓝 (f i)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hf i)
    filter_upwards [h3.eventually (ball_mem_nhds _ hτ)] with n hn1
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (ofReal_action_le_clusterMass measurableSet_ball hn1)
    have h4 := hδ.2.1 (e i)
    rw [abs_of_nonneg (not_lt.1 fun h0 => hneg i h0 rfl)] at h4
    linarith [hδ.1]
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, T', w, Z, f, hφ₁.comp (hφ₂.comp hφ₃), hn'.comp hφ₃, hT',
    ⟨hw, fun z hz => ?_⟩, hTT', huw, fun i => (hf i).comp hφ₃.tendsto_atTop, hfZ,
    fun a ha hneg τ hτ => hφ₃.tendsto_atTop.eventually (hmass a ha hneg τ hτ)⟩
  have h3 := (huw.tendsto_prod hw.contDiffOn hw.isOpen uniqueDiffOn_upperHalf hz).1.comp
    (tendsto_const_prod hz)
  exact le_of_tendsto h3.fst_nhds.norm (hφ₃.tendsto_atTop.eventually (hR z hz))

end KnotContact.Compactness
