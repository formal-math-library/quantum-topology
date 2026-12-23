/-
A short translation of a subdomain near a typical point commutes with the boundary group.
-/
import Canon.Lemmas.Kleinian.Gluing.JoinSetting
import Canon.Lemmas.Kleinian.Gluing.LimitDifferential
import Canon.Lemmas.Kleinian.Univalent.NormalFamily

/-!
# A short translation at a typical point commutes with the group of the domain

At a typical point let `g` preserve a subdomain and move points at bounded distance in it very
little.  In a limit of such data `g` becomes a parabolic map or the identity: its trace tends to
`± 2`.  Its fixed point is not in the limit domain, by rigidity of the differential.  At a point
where it moves very little it is therefore close to `± 1` in the scale of the domain, where some
element of the group of the domain has bounded entries: by Jørgensen they commute.

## Main results

* `Kleinian.Gluing.tendsto_inCoordinate`: coordinates depend continuously on the point.
* `Kleinian.Gluing.exists_join_threshold`: the result.
-/

open Complex Metric Set Filter Topology MeasureTheory Kleinian.Deformation Kleinian.Univalent
open scoped ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The entries in a coordinate depend continuously on the matrix and the coordinate. -/
theorem tendsto_inCoordinate {ι : Type*} {l : Filter ι} {g : ι → SL(2, ℂ)} {M : SL(2, ℂ)}
    {w : ι → ℂ} {w₀ : ℂ} {s : ι → ℂˣ} {s₀ : ℂˣ}
    (hg : ∀ i j, Tendsto (fun n => g n i j) l (𝓝 (M i j))) (hw : Tendsto w l (𝓝 w₀))
    (hs : Tendsto (fun n => (s n : ℂ)) l (𝓝 (s₀ : ℂ))) (i j : Fin 2) :
    Tendsto (fun n => inCoordinate (w n) (s n) (g n) i j) l
      (𝓝 (inCoordinate w₀ s₀ M i j)) := by
  obtain ⟨a, b, c, d⟩ := inCoordinate_apply w₀ s₀ M
  fin_cases i <;> fin_cases j
  · simpa [a, fun n => (inCoordinate_apply (w n) (s n) (g n)).1] using
      (hg 0 0).sub ((hg 1 0).mul hw)
  · have hQ : Tendsto (fun n => fixedPolynomial (g n) (w n)) l (𝓝 (fixedPolynomial M w₀)) :=
      (((hg 1 0).mul (hw.pow 2)).add (((hg 1 1).sub (hg 0 0)).mul hw)).sub (hg 0 1)
    simpa [b, Pi.div_def, fun n => (inCoordinate_apply (w n) (s n) (g n)).2.1] using
      hQ.neg.div hs s₀.ne_zero
  · simpa [c, fun n => (inCoordinate_apply (w n) (s n) (g n)).2.2.1] using (hg 1 0).mul hs
  · simpa [d, fun n => (inCoordinate_apply (w n) (s n) (g n)).2.2.2] using
      ((hg 1 0).mul hw).add (hg 1 1)

/-- A bounded sequence of matrices of determinant one has a convergent subsequence. -/
theorem exists_subseq_tendsto_entries {g : ℕ → SL(2, ℂ)} {K : ℝ} (hg : ∀ n i j, ‖g n i j‖ ≤ K) :
    ∃ (ns : ℕ → ℕ) (M : SL(2, ℂ)), StrictMono ns ∧
      ∀ i j, Tendsto (fun n => g (ns n) i j) atTop (𝓝 (M i j)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hg 0 0 0)
  obtain ⟨L, -, ns, hns, hlim⟩ := tendsto_subseq_of_bounded
    (x := fun n => (fun i j => g n i j : Fin 2 → Fin 2 → ℂ))
    (Metric.isBounded_closedBall (x := (0 : Fin 2 → Fin 2 → ℂ)) (r := K))
    fun n => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hK).2 fun i =>
      (pi_norm_le_iff_of_nonneg hK).2 fun j => hg n i j)
  have hent : ∀ i j, Tendsto (fun n => g (ns n) i j) atTop (𝓝 (L i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) j
  refine ⟨ns, ⟨Matrix.of L, tendsto_nhds_unique (f := fun n => (g (ns n)).val.det) (l := atTop) ?_
    (tendsto_const_nhds.congr fun n => ((g (ns n)).det_coe).symm)⟩, hns, hent⟩
  simp only [Matrix.det_fin_two, Matrix.of_apply]
  exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))

/-- **A short translation at a typical point commutes with an element of the group of the
domain.**  For bounds `C` of the frames, `ρA` of the short loops of the domain and `R` of the
distances of the points moved little, there are thresholds `τ₀` and `η`: an element of the group
that preserves a subdomain through the typical point, moves it within `R (1/2)` and, for each `τ`
from `τ₀` on, some point within `R τ` of it by at most `τ`, commutes with a non-trivial element of
the group of the domain. -/
theorem exists_join_threshold {ρA : ℝ} (hρA : ρA < 1) (C : ℝ → ℝ) (R : ℝ → ℝ)
    (hR : ∀ τ, R τ < 1) :
    ∃ τ₀ ∈ Ioc (0 : ℝ) (1 / 2), ∃ η > 0, ∀ (Γ : Subgroup SL(2, ℂ)), DiscreteTopology Γ →
      (∀ g ∈ Γ, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) →
      ∀ (H : Set SL(2, ℂ)) (f k φ μ : ℂ → ℂ) (g : SL(2, ℂ)), H ⊆ Γ →
      TypicalFrame C η Γ f φ μ →
      (∀ v ∈ ball (0 : ℂ) 1, ∃ h ∈ H, h ≠ 1 ∧ (∀ ζ ∈ ball (0 : ℂ) 1, h 1 0 * f ζ + h 1 1 ≠ 0) ∧
        moebiusMap h '' (f '' ball 0 1) = f '' ball 0 1 ∧
        ∃ v', ‖v'‖ ≤ ρA ∧ recentredChart f v v' = moebiusMap h (f v)) →
      g ∈ Γ → DifferentiableOn ℂ k (ball 0 1) → InjOn k (ball 0 1) → k 0 = 0 →
      k '' ball 0 1 ⊆ f '' ball 0 1 →
      (∀ ζ ∈ ball (0 : ℂ) 1, g 1 0 * k ζ + g 1 1 ≠ 0) →
      (∀ ζ ∈ ball (0 : ℂ) 1, moebiusMap g (k ζ) ≠ k ζ) →
      moebiusMap g '' (k '' ball 0 1) = k '' ball 0 1 →
      (∃ u, ‖u‖ ≤ R (1 / 2) ∧ k u = moebiusMap g (k 0)) →
      (∀ τ ∈ Icc τ₀ (1 / 2), ∃ u, ‖u‖ ≤ R τ ∧
        ∃ u', ‖u'‖ ≤ τ ∧ recentredChart k u u' = moebiusMap g (k u)) →
      ∃ h ∈ H, h ≠ 1 ∧ Commute g h := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, η₀, hη₀, hK⟩ := exists_entries_le_of_frame C (hR (1 / 2))
  obtain ⟨B, hB, hdisp⟩ := exists_displacement_bound
  obtain ⟨A, hA, hentA⟩ := exists_entries_bound hρA
  set T : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hTdef
  have hT : ∀ n, T n ∈ Ioc (0 : ℝ) (1 / 2) := fun n => by
    refine ⟨by positivity, ?_⟩
    exact one_div_le_one_div_of_le two_pos (le_add_of_nonneg_left n.cast_nonneg)
  set E : ℕ → ℝ := fun n => min η₀ (T n) with hEdef
  have hE : ∀ n, 0 < E n := fun n => lt_min hη₀ (hT n).1
  have hT0 : Tendsto T atTop (𝓝 0) := by
    simpa [hTdef, Nat.cast_add, add_assoc] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
        fun n => (by simp [add_assoc]; norm_num : ((fun n : ℕ => (1 : ℝ) / (n + 1)) ∘
          fun a => a + 1) n = 1 / ((n : ℝ) + 2))
  choose Γ hdisc htf H f k φ μ g hHΓ hfr hloop hgΓ hk hki hk0 hsub hpole hfix himage hmove0 hmove
    hno using fun n => hcon (T n) (hT n) (E n) (hE n)
  -- limits of the maps and of the charts
  obtain ⟨ns₁, M, hns₁, hM₁⟩ := exists_subseq_tendsto_entries fun n =>
    hK (E n) _ (f n) (k n) (φ n) (μ n) (g n) (min_le_left _ _) (hE n).le (hfr n) (hgΓ n) (hk n)
      (hki n) (hk0 n) (hsub n) (hpole n) (himage n) (hmove0 n)
  obtain ⟨F, ns₂, hns₂, hF, hFi, hflim⟩ := exists_subseq_tendstoLocallyUniformlyOn
    (f := fun n => f (ns₁ n)) (M := 0) (a := 1) (b := 1)
    (fun n => (hfr _).differentiableOn_chart) (fun n => (hfr _).injOn_chart)
    (fun n => by simp [(hfr _).chart_zero]) one_pos (fun n => by simp [(hfr _).deriv_chart_zero])
    (fun n => by simp [(hfr _).deriv_chart_zero])
  set σ : ℕ → ℕ := fun n => ns₁ (ns₂ n) with hσ
  have hσtop : Tendsto σ atTop atTop := (hns₁.comp hns₂).tendsto_atTop
  have hM : ∀ i j, Tendsto (fun n => g (σ n) i j) atTop (𝓝 (M i j)) := fun i j =>
    (hM₁ i j).comp hns₂.tendsto_atTop
  have hTσ : Tendsto (fun n => T (σ n)) atTop (𝓝 0) := hT0.comp hσtop
  have hF0 : F 0 = 0 := tendsto_nhds_unique (hflim.tendsto_at (mem_ball_self one_pos))
    (tendsto_const_nhds.congr fun n => ((hfr (ns₁ (ns₂ n))).chart_zero).symm)
  -- the trace of the limit
  have hsmall : ∀ τ ∈ Ioc (0 : ℝ) (1 / 2), ∀ᶠ n in atTop, ∃ u, ‖u‖ ≤ R τ ∧
      ‖fixedPolynomial (g (σ n)) (k (σ n) u)‖ ≤
        B * τ * ‖deriv (recentredChart (k (σ n)) u) 0‖ ∧
      ‖(g (σ n) 0 0 + g (σ n) 1 1) ^ 2 - 4‖ ≤ B * τ ^ 2 := fun τ hτ => by
    filter_upwards [hTσ.eventually (eventually_le_nhds hτ.1)] with n hn
    obtain ⟨u, hu, u', hu', hmoved⟩ := hmove (σ n) τ ⟨hn, hτ.2⟩
    obtain ⟨hd, hi, him⟩ := recentredChart_spec (hk (σ n)) (hki (σ n)) (hu.trans_lt (hR τ))
    have hpt : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ z ∈ ball (0 : ℂ) 1,
        recentredChart (k (σ n)) u ζ = k (σ n) z := fun ζ hζ => by
      obtain ⟨z, hz, he⟩ := him.subset (mem_image_of_mem _ hζ)
      exact ⟨z, hz, he.symm⟩
    obtain ⟨h1, h2⟩ := hdisp _ (g (σ n)) hd hi
      (fun ζ hζ => by obtain ⟨z, hz, he⟩ := hpt ζ hζ; rw [he]; exact hpole (σ n) z hz)
      (fun ζ hζ => by obtain ⟨z, hz, he⟩ := hpt ζ hζ; rw [he]; exact hfix (σ n) z hz)
      (by rw [him]; exact himage (σ n)) u' τ hu' hτ.2 (by rwa [recentredChart_zero])
    rw [recentredChart_zero] at h1
    exact ⟨u, hu, h1, h2⟩
  obtain ⟨e, he, htrace⟩ : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ M 0 0 + M 1 1 = 2 * e := by
    have hlim : Tendsto (fun n => ‖(g (σ n) 0 0 + g (σ n) 1 1) ^ 2 - 4‖) atTop
        (𝓝 ‖(M 0 0 + M 1 1) ^ 2 - 4‖) := ((((hM 0 0).add (hM 1 1)).pow 2).sub_const 4).norm
    have hle : ∀ τ ∈ Ioc (0 : ℝ) (1 / 2), ‖(M 0 0 + M 1 1) ^ 2 - 4‖ ≤ B * τ ^ 2 := fun τ hτ =>
      le_of_tendsto hlim ((hsmall τ hτ).mono fun n ⟨u, _, _, h⟩ => h)
    have h0 : ‖(M 0 0 + M 1 1) ^ 2 - 4‖ ≤ 0 := by
      refine ge_of_tendsto (f := fun n => B * T n ^ 2) (x := atTop) ?_
        (.of_forall fun n => hle _ (hT n))
      simpa using (hT0.pow 2).const_mul B
    have h4 : (M 0 0 + M 1 1) ^ 2 = (2 : ℂ) ^ 2 := by
      rw [norm_le_zero_iff, sub_eq_zero] at h0
      rw [h0]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, mul_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  -- the matrices of trace two
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨N, hN, hNμ⟩ : ∃ N : SL(2, ℂ) → SL(2, ℂ), (∀ x i j, N x i j = e * x i j) ∧
      ∀ x ν, beltramiPullback (N x) ν = beltramiPullback x ν := by
    rcases he with rfl | rfl
    · exact ⟨id, fun x i j => (one_mul _).symm, fun x ν => rfl⟩
    · refine ⟨fun x => -x, fun x i j => by simp, fun x ν => funext fun z => ?_⟩
      have hu : -x 1 0 * z + -x 1 1 = -(x 1 0 * z + x 1 1) := by ring
      have hv : -x 0 0 * z + -x 0 1 = -(x 0 0 * z + x 0 1) := by ring
      simp only [beltramiPullback, moebiusMap, moebiusDeriv, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.neg_apply, hu, hv, neg_div_neg_eq, neg_sq]
  set M' := N M with hM'
  have htr : M' 0 0 + M' 1 1 = 2 := by
    rw [hM', hN, hN, ← mul_add, htrace]
    linear_combination 2 * he2
  -- no fixed point in the limit domain
  have hout : M' 1 0 ≠ 0 → (M' 0 0 - 1) / M' 1 0 ∉ F '' ball 0 1 := by
    rintro hc ⟨ξ, hξ, hξx⟩
    obtain ⟨r, hξr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hξ)
    obtain ⟨r₂, hrr₂, hr₂1⟩ := exists_between hr1
    have hr0 : 0 < r := (norm_nonneg ξ).trans_lt hξr
    have hr₂0 : 0 < r₂ := hr0.trans hrr₂
    have hscale : ∀ a : ℝ, 0 < a → a ≤ 1 →
        MapsTo (fun z : ℂ => (a : ℂ) * z) (ball 0 1) (ball 0 a) := fun a ha ha' z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le]
      nlinarith
    have hinjs : ∀ a : ℝ, 0 < a → InjOn (fun z : ℂ => (a : ℂ) * z) (ball 0 1) :=
      fun a ha x _ y _ hxy => mul_left_cancel₀ (ofReal_ne_zero.2 ha.ne') hxy
    have hms : ∀ a : ℝ, 0 < a → a ≤ 1 → MapsTo (fun z : ℂ => (a : ℂ) * z) (ball 0 1) (ball 0 1) :=
      fun a ha ha' => (hscale a ha ha').mono_right (ball_subset_ball ha')
    have hsurj : ∀ a : ℝ, 0 < a → ∀ z ∈ ball (0 : ℂ) a,
        ∃ w ∈ ball (0 : ℂ) 1, (a : ℂ) * w = z := fun a ha z hz => by
      refine ⟨z / a, ?_, mul_div_cancel₀ _ (ofReal_ne_zero.2 ha.ne')⟩
      rw [mem_ball_zero_iff] at hz ⊢
      rwa [norm_div, norm_real, Real.norm_of_nonneg ha.le, div_lt_one ha]
    have hev : ∀ᶠ n in atTop,
        F '' closedBall 0 r ⊆ f (σ n) '' ball 0 r₂ := by
      have h := eventually_subset_image (l := atTop) (f := fun n z => f (σ n) ((r₂ : ℂ) * z))
        (F := fun z => F ((r₂ : ℂ) * z))
        (fun n => (hfr (σ n)).differentiableOn_chart.comp (differentiableOn_id.const_mul _)
          (hms r₂ hr₂0 hr₂1.le))
        (fun n => (hfr (σ n)).injOn_chart.comp (hinjs r₂ hr₂0) (hms r₂ hr₂0 hr₂1.le))
        (hflim.comp (fun z => (r₂ : ℂ) * z) (hms r₂ hr₂0 hr₂1.le) (continuousOn_const.mul
          continuousOn_id)) (hFi.comp (hinjs r₂ hr₂0) (hms r₂ hr₂0 hr₂1.le))
        ((isCompact_closedBall 0 r).image_of_continuousOn
          (hF.continuousOn.mono (closedBall_subset_ball hr1))) (fun y ⟨z, hz, hzy⟩ => by
          obtain ⟨w, hw, hwz⟩ := hsurj r₂ hr₂0 z (closedBall_subset_ball hrr₂ hz)
          exact ⟨w, hw, by simp [hwz, hzy]⟩)
      filter_upwards [h] with n hn y hy
      obtain ⟨w, hw, rfl⟩ := hn hy
      exact ⟨_, hscale r₂ hr₂0 hr₂1.le hw, rfl⟩
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
    set ν : ℕ → ℕ := fun n => σ (n + n₀) with hν
    have hO : ∀ n, (fun z => F ((r : ℂ) * z)) '' ball 0 1 ⊆ f (ν n) '' ball 0 r₂ := fun n => by
      rintro _ ⟨z, hz, rfl⟩
      exact hn₀ (n + n₀) (Nat.le_add_left _ _)
        (mem_image_of_mem F (ball_subset_closedBall (hscale r hr0 hr1.le hz)))
    have hνtop : Tendsto ν atTop atTop := hσtop.comp (tendsto_add_atTop_nat n₀)
    refine false_of_tendsto_parabolic (θ := fun z => F ((r : ℂ) * z)) (C := C r₂)
      (φ := fun n => φ (ν n)) (μ := fun n => μ (ν n)) (g := fun n => N (g (ν n))) (M := M')
      (hF.comp (differentiableOn_id.const_mul _) (hms r hr0 hr1.le))
      (hFi.comp (hinjs r hr0) (hms r hr0 hr1.le)) (by simpa using hF0)
      (fun n => (hfr (ν n)).differentiableOn.mono
        ((hO n).trans (image_mono (ball_subset_ball hr₂1.le))))
      (fun n z hz => by
        obtain ⟨w, hw, rfl⟩ := hO n hz
        exact (hfr (ν n)).norm_le r₂ hr₂1 w (ball_subset_closedBall hw))
      (fun n => (hfr (ν n)).apply_zero) (fun n => (hfr (ν n)).measurable)
      (fun n => (hfr (ν n)).norm_coefficient_le) ?_
      (fun n => by rw [hNμ]; exact (hfr (ν n)).invariant _ (hgΓ (ν n))) ?_ htr hc ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n => ENNReal.ofReal (C r₂ * E (ν n))) ?_ (fun n => zero_le) fun n =>
        (lintegral_mono_set (hO n)).trans ((hfr (ν n)).loss_le r₂ hr₂1)
      have hEν : Tendsto (fun n => E (ν n)) atTop (𝓝 0) :=
        squeeze_zero (fun n => (hE _).le) (fun n => min_le_right _ _) (hT0.comp hνtop)
      simpa using ENNReal.tendsto_ofReal (hEν.const_mul (C r₂))
    · refine Hyperbolic.Jorgensen.tendsto_of_entries ?_ ?_ ?_ ?_ <;>
        (simp only [hM', hN, hν]
         exact ((hM _ _).comp (tendsto_add_atTop_nat n₀)).const_mul e)
    · obtain ⟨w, hw, hwξ⟩ := hsurj r hr0 ξ (mem_ball_zero_iff.2 hξr)
      exact ⟨w, hw, by simp [hwξ, hξx]⟩
  -- choose the small displacement
  set c₁ := 320 * B * (1 + 640 + 640 ^ 2) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set τ := min (1 / 2) (1 / (c₁ * (33 + 128 * A ^ 2))) with hτdef
  have hτ : τ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩
  -- the points moved little, in the chart of the domain
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hsmall τ hτ)
  choose u hu hQ _ using fun n => hn₁ (n + n₁) (Nat.le_add_left _ _)
  have hvex : ∀ n, ∃ v : ℂ, ‖v‖ ≤ ‖u n‖ ∧ f (σ (n + n₁)) v = k (σ (n + n₁)) (u n) := fun n =>
    exists_eq_of_image_subset (hfr _).differentiableOn_chart (hfr _).injOn_chart (hk _)
      ((hk0 _).trans (hfr _).chart_zero.symm) (hsub _) ((hu n).trans_lt (hR τ))
  choose v hv hfv using hvex
  obtain ⟨v₀, hv₀, ms, hms, hvlim⟩ := (isCompact_closedBall (0 : ℂ) (R τ)).tendsto_subseq
    (x := v) fun n => mem_closedBall_zero_iff.2 ((hv n).trans (hu n))
  set κ : ℕ → ℕ := fun n => σ (ms n + n₁) with hκ
  have hshift : Tendsto (fun n => ms n + n₁) atTop atTop :=
    (tendsto_add_atTop_nat n₁).comp hms.tendsto_atTop
  have hκtop : Tendsto κ atTop atTop := hσtop.comp hshift
  have hv1 : ∀ n, ‖v (ms n)‖ < 1 := fun n => ((hv _).trans (hu _)).trans_lt (hR τ)
  have hv₀1 : ‖v₀‖ < 1 := (mem_closedBall_zero_iff.1 hv₀).trans_lt (hR τ)
  have hcb : closedBall (0 : ℂ) (R τ) ⊆ ball 0 1 := closedBall_subset_ball (hR τ)
  have huni : ∀ {G : ℂ → ℂ} {Gn : ℕ → ℂ → ℂ}, TendstoLocallyUniformlyOn Gn G atTop (ball 0 1) →
      ContinuousOn G (ball 0 1) →
      Tendsto (fun n => Gn (ms n + n₁) (v (ms n))) atTop (𝓝 (G v₀)) := fun {G Gn} hG hGc =>
    TendstoUniformlyOn.tendsto_comp (F := fun n => Gn (ms n + n₁))
      (fun U hU => hshift.eventually (((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
        hG _ hcb (isCompact_closedBall _ _)) U hU))
      ((hGc.mono hcb).continuousWithinAt hv₀)
      (tendsto_nhdsWithin_iff.2 ⟨hvlim, .of_forall fun n =>
        mem_closedBall_zero_iff.2 ((hv _).trans (hu _))⟩)
  have hw : Tendsto (fun n => f (κ n) (v (ms n))) atTop (𝓝 (F v₀)) := huni hflim hF.continuousOn
  have hd : Tendsto (fun n => deriv (f (κ n)) (v (ms n))) atTop (𝓝 (deriv F v₀)) :=
    huni (hflim.deriv (.of_forall fun n => (hfr _).differentiableOn_chart) isOpen_ball)
      (hF.deriv isOpen_ball).continuousOn
  have hne : ∀ {h : ℂ → ℂ} {x : ℂ}, DifferentiableOn ℂ h (ball 0 1) → InjOn h (ball 0 1) →
      ‖x‖ < 1 → deriv (recentredChart h x) 0 ≠ 0 := fun {h x} hh hhi hx =>
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball (recentredChart_spec hh hhi hx).1
      (recentredChart_spec hh hhi hx).2.1 (mem_ball_self one_pos)
  set S₀ : ℂˣ := Units.mk0 _ (hne hF hFi hv₀1) with hS₀
  set S : ℕ → ℂˣ := fun n => Units.mk0 _ (hne (hfr (κ n)).differentiableOn_chart
    (hfr (κ n)).injOn_chart (hv1 n)) with hS
  have hSlim : Tendsto (fun n => (S n : ℂ)) atTop (𝓝 (S₀ : ℂ)) := by
    simp only [hS, hS₀, Units.val_mk0, deriv_recentredChart_zero hF hv₀1,
      fun n => deriv_recentredChart_zero (hfr (κ n)).differentiableOn_chart (hv1 n)]
    exact hd.mul ((continuous_ofReal.tendsto _).comp ((hvlim.norm.pow 2).const_sub 1))
  have hent : ∀ i j, Tendsto (fun n => N (g (κ n)) i j) atTop (𝓝 (M' i j)) := fun i j => by
    simp only [hM', hN, hκ]
    exact ((hM i j).comp hshift).const_mul e
  have hcoord := tendsto_inCoordinate hent hw hSlim
  set P := inCoordinate (F v₀) S₀ M' with hP
  -- the upper right entry is small
  have hb : ‖P 0 1‖ ≤ 320 * B * τ := by
    refine le_of_tendsto (hcoord 0 1).norm (.of_forall fun n => ?_)
    have hk' := recentredChart_spec (hk (κ n)) (hki (κ n)) ((hu (ms n)).trans_lt (hR τ))
    have hf' := recentredChart_spec (hfr (κ n)).differentiableOn_chart (hfr (κ n)).injOn_chart
      (hv1 n)
    have hle := norm_deriv_le_of_image_subset hf'.1 hf'.2.1 hk'.1 hk'.2.1
      (by rw [recentredChart_zero, recentredChart_zero]; exact (hfv (ms n)).symm)
      (by rw [hk'.2.2, hf'.2.2]; exact hsub (κ n))
    have hNQ : fixedPolynomial (N (g (κ n))) (f (κ n) (v (ms n))) =
        e * fixedPolynomial (g (κ n)) (k (κ n) (u (ms n))) := by
      rw [show f (κ n) (v (ms n)) = k (κ n) (u (ms n)) from hfv (ms n)]
      simp only [fixedPolynomial, hN]
      ring
    rw [(inCoordinate_apply _ _ _).2.1, norm_div, norm_neg, hNQ, norm_mul,
      show ‖e‖ = 1 by rcases he with rfl | rfl <;> norm_num, one_mul, hS, Units.val_mk0,
      div_le_iff₀ (norm_pos_iff.2 (hne (hfr (κ n)).differentiableOn_chart (hfr (κ n)).injOn_chart
        (hv1 n)))]
    refine (hQ (ms n)).trans ?_
    calc B * τ * ‖deriv (recentredChart (k (κ n)) (u (ms n))) 0‖
        ≤ B * τ * (320 * ‖deriv (recentredChart (f (κ n)) (v (ms n))) 0‖) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hB.le hτ.1.le)
      _ = _ := by ring
  have hPtr : P 0 0 + P 1 1 = 2 := by
    obtain ⟨a, -, -, d⟩ := inCoordinate_apply (F v₀) S₀ M'
    rw [hP, a, d, ← htr]
    ring
  -- so it is close to the identity
  have hPnear : ∀ i j, ‖(P.val - 1) i j‖ ≤ c₁ * τ := by
    rcases norm_fixedPoint_lt_or_norm_sub_one_le P hPtr (ρ := 1 / 640) (by norm_num) with
      ⟨hc, hfix'⟩ | h
    · refine absurd ?_ (hout (fun h0 => hc (by
        rw [hP, (inCoordinate_apply _ _ _).2.2.1, h0, zero_mul])))
      obtain ⟨hF', hFi', hFim⟩ := recentredChart_spec hF hFi hv₀1
      rw [← hFim]
      refine ball_subset_image hF' hFi' ?_
      rw [recentredChart_zero, mem_ball_iff_norm]
      have hS0 : (S₀ : ℂ) ≠ 0 := S₀.ne_zero
      have hc' : M' 1 0 ≠ 0 := fun h0 => hc (by
        rw [hP, (inCoordinate_apply _ _ _).2.2.1, h0, zero_mul])
      have hx : (M' 0 0 - 1) / M' 1 0 - F v₀ = (S₀ : ℂ) * ((P 0 0 - 1) / P 1 0) := by
        rw [hP, (inCoordinate_apply _ _ _).1, (inCoordinate_apply _ _ _).2.2.1]
        field_simp
        ring
      rw [hx, norm_mul, hS₀, Units.val_mk0, one_mul]
      have hpos := norm_pos_iff.2 (hne hF hFi hv₀1)
      nlinarith
    · intro i j
      refine (h i j).trans ?_
      rw [hc₁, show (1 + 1 / (1 / 640 : ℝ) + 1 / (1 / 640) ^ 2) = 1 + 640 + 640 ^ 2 by norm_num,
        mul_right_comm _ _ τ]
      exact mul_le_mul_of_nonneg_right hb (by norm_num)
  -- Jørgensen
  have hnear : ∀ᶠ n in atTop, ∀ i j,
      ‖inCoordinate (f (κ n) (v (ms n))) (S n) (N (g (κ n))) i j -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 2 * (c₁ * τ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have hpos : 0 < c₁ * τ := mul_pos hc₁0 hτ.1
    have hlim := ((hcoord i j).sub_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).norm
    refine (hlim.eventually (eventually_lt_nhds ?_)).mono fun n hn => hn.le
    show ‖P i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ < _
    have := hPnear i j
    rw [Matrix.sub_apply] at this
    linarith
  obtain ⟨n, hn⟩ := hnear.exists
  obtain ⟨h, hhH, hh1, hhpole, hhimage, v', hv', hhmove⟩ :=
    hloop (κ n) (v (ms n)) (mem_ball_zero_iff.2 (hv1 n))
  obtain ⟨hd', hi', him'⟩ := recentredChart_spec (hfr (κ n)).differentiableOn_chart
    (hfr (κ n)).injOn_chart (hv1 n)
  obtain ⟨-, hhA⟩ := hentA _ h hd' hi'
    (fun ζ hζ => by
      obtain ⟨z, hz, he'⟩ := him'.subset (mem_image_of_mem _ hζ)
      rw [← he']; exact hhpole z hz)
    (by rw [him']; exact hhimage) v' hv' (by rwa [recentredChart_zero]) (S n) rfl
  rw [recentredChart_zero] at hhA
  have hcτ : c₁ * τ ≤ 1 / (33 + 128 * A ^ 2) := by
    calc c₁ * τ ≤ c₁ * (1 / (c₁ * (33 + 128 * A ^ 2))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁0.le
      _ = _ := by field_simp
  have hpos : 0 < c₁ * τ := mul_pos hc₁0 hτ.1
  have hD : c₁ * τ * (33 + 128 * A ^ 2) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hcτ
  have hle1 : c₁ * τ ≤ 1 / 33 := by nlinarith [sq_nonneg A]
  refine hno (κ n) h hhH hh1 ?_
  have : DiscreteTopology (Γ (κ n)) := hdisc (κ n)
  refine Hyperbolic.commute_of_jorgensen_lt (fun a ha j hj h => .inl (htf (κ n) a ha j hj h))
    (hgΓ (κ n)) (hHΓ (κ n) hhH)
    (jorgensen_lt_of_coordinate (f (κ n) (v (ms n))) (S n) (n := 2 * (c₁ * τ)) (K := A)
      (by linarith) hhA ⟨e, he, fun i j => ?_⟩ (by nlinarith [sq_nonneg A]))
  have hsign : inCoordinate (f (κ n) (v (ms n))) (S n) (N (g (κ n))) i j =
      e * inCoordinate (f (κ n) (v (ms n))) (S n) (g (κ n)) i j := by
    obtain ⟨a, b, c, d⟩ := inCoordinate_apply (f (κ n) (v (ms n))) (S n) (g (κ n))
    obtain ⟨a', b', c', d'⟩ := inCoordinate_apply (f (κ n) (v (ms n))) (S n) (N (g (κ n)))
    fin_cases i <;> fin_cases j <;>
      simp [a, b, c, d, a', b', c', d', fixedPolynomial, hN] <;> ring
  have h1 := hn i j
  rw [hsign] at h1
  refine le_trans (le_of_eq ?_) h1
  have hen : ‖e‖ = 1 := by rcases he with rfl | rfl <;> norm_num
  conv_rhs => rw [← one_mul ‖_‖, ← hen, ← norm_mul, mul_sub, ← mul_assoc, he2, one_mul]

end Kleinian.Gluing
