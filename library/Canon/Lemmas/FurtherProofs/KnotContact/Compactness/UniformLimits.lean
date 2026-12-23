/-
Uniform limits of curves for the members of a family of targets.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Rescaling

/-!
# Uniform limits of curves

Curves that converge locally uniformly have locally bounded gradients, as a limit in coordinates of
small scale would be constant.  Therefore they converge with all derivatives.

## Main results

* `KnotContact.Compactness.IsFamily.exists_gradientSize_le`: the gradients are locally bounded.
* `KnotContact.Compactness.IsFamily.tendstoSmoothlyOn`: the derivatives converge.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {S : Set ℂ}

/-- **Curves that converge uniformly have locally bounded gradients.** -/
theorem IsFamily.exists_gradientSize_le (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : S = univ ∨ S = upperHalf) {D : Set ℂ} (hD : IsOpen D) {T : ℕ → Target}
    (hT : ∀ n, T n ∈ 𝒯) {u : ℕ → ℂ → Phase}
    (hu : ∀ z ∈ D ∩ S, ∃ r > 0, ∀ᶠ n in atTop, IsCurve (T n).acs L S (ball z r) (u n))
    {w : ℂ → Phase} (hw : ContinuousOn w (D ∩ S)) (hw' : MapsTo w (D ∩ S) punctured)
    (huw : TendstoLocallyUniformlyOn u w atTop (D ∩ S)) {z : ℂ} (hz : z ∈ D ∩ S) :
    ∃ r > 0, ∃ G : ℝ, ∀ᶠ n in atTop, IsCurve (T n).acs L S (ball z r) (u n) ∧
      ∀ y ∈ ball z r ∩ S, gradientSize S (u n) y ≤ G := by
  by_contra! hcon
  have hjoint := tendsto_prod_nhdsWithin huw hw hz
  set R := ‖(w z).1‖ + 1
  obtain ⟨r₁, hr₁, hcu⟩ := hu z hz
  -- a ball on which the curves are bounded
  obtain ⟨r₀, hr₀, hb⟩ : ∃ r > 0, ball z r ⊆ D ∧ ∀ᶠ n in atTop,
      IsBoundedCurve (T n) L R S (ball z r) (u n) := by
    have h1 := ((continuous_fst.norm.tendsto (w z)).comp hjoint).eventually_le_const
      (lt_add_one ‖(w z).1‖)
    obtain ⟨t, ht, h2⟩ := mem_prod_iff_right.1 h1
    obtain ⟨r₂, hr₂, h3⟩ := Metric.mem_nhdsWithin_iff.1 ht
    obtain ⟨r₃, hr₃, h4⟩ := Metric.isOpen_iff.1 hD z hz.1
    have h5 : ball z (min r₁ (min r₂ r₃)) ⊆ D := (ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _))).trans h4
    refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), h5, ?_⟩
    filter_upwards [hcu, h2] with n hn hn'
    refine ⟨hn.mono isOpen_ball (ball_subset_ball (min_le_left _ _)),
      fun y hy => hn' y (h3 ⟨?_, ?_⟩)⟩
    · exact ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy.1
    · exact ⟨h5 hy.1, hy.2⟩
  have hsel : ∀ k : ℕ, ∃ n ≥ k, IsBoundedCurve (T n) L R S (ball z r₀) (u n) ∧
      ∃ y ∈ ball z (r₀ / (2 * (k + 1))) ∩ S, (k + 1 : ℝ) ^ 2 < gradientSize S (u n) y := fun k => by
    have hk : r₀ / (2 * (k + 1)) ≤ r₀ := div_le_self hr₀.le (by linarith [k.cast_nonneg (α := ℝ)])
    obtain ⟨n, hn, hn', hn''⟩ := ((hcon (r₀ / (2 * (k + 1))) (by positivity)
      ((k + 1 : ℝ) ^ 2)).and_eventually (hb.2.and (eventually_ge_atTop k))).exists
    exact ⟨n, hn'', hn', hn (hn'.toIsCurve.mono isOpen_ball (ball_subset_ball hk))⟩
  choose N hN hcurve y hy hyg using hsel
  have hrk : ∀ k : ℕ, 0 < r₀ / (2 * (k + 1)) := fun k => by positivity
  have hrk' : ∀ k : ℕ, r₀ / (2 * (k + 1)) ≤ r₀ / 2 := fun k =>
    div_le_div_of_nonneg_left hr₀.le two_pos (by linarith [k.cast_nonneg (α := ℝ)])
  have hsub : ∀ k, ball (y k) (r₀ / (2 * (k + 1))) ⊆ ball z r₀ := fun k =>
    ball_subset_ball' (by linarith [hrk' k, mem_ball.1 (hy k).1])
  have hgrow : Tendsto (fun k : ℕ => r₀ / (2 * (k + 1)) * gradientSize S (u (N k)) (y k)) atTop
      atTop := by
    refine tendsto_atTop_mono (f := fun k : ℕ => r₀ / 2 * (k + 1)) (fun k => ?_) ?_
    · have h1 : r₀ / 2 * (k + 1) = r₀ / (2 * (k + 1)) * (k + 1 : ℝ) ^ 2 := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hyg k).le (hrk k).le
    · exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
        (half_pos hr₀)
  obtain ⟨S', T', w', φ, b, ρ, s, hS', hT', hw'', -, ⟨ζ₁, hζ₁, hζ₁'⟩, hφ, hρs, h3, -, h5⟩ :=
    h.exists_rescaled hL hS (fun k => hT (N k)) (fun k => (hy k).2) hrk
      (fun k => (hcurve k).mono isOpen_ball (hsub k)) hgrow
  have hφ' := hφ.tendsto_atTop
  have hr0 : Tendsto (fun k : ℕ => r₀ / (2 * (k + 1))) atTop (𝓝 0) :=
    ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
      two_pos).const_div_atTop r₀
  have hx : ∀ ζ ∈ S', Tendsto (fun j => u (N (φ j)) (b j + ρ j * ζ)) atTop (𝓝 (w z)) := by
    intro ζ hζ
    have h6 : ∀ᶠ j in atTop, b j + ρ j * ζ ∈ ball (y (φ j)) (r₀ / (2 * (φ j + 1))) ∩ S := by
      filter_upwards [h3 (‖ζ‖ + 1)] with j hj
      have := hj ζ (mem_ball_zero_iff.2 (lt_add_one _))
      exact ⟨this.1, this.2.2 hζ⟩
    refine hjoint.comp ((tendsto_atTop_mono hN tendsto_id).comp hφ' |>.prodMk
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 ?_, h6.mono fun j hj =>
        ⟨hb.1 (hsub _ hj.1), hj.2⟩⟩))
    refine squeeze_zero' (Eventually.of_forall fun j => dist_nonneg) (h6.mono fun j hj => ?_)
      (by simpa using (hr0.comp hφ').add (hr0.comp hφ'))
    exact (dist_triangle _ (y (φ j)) _).trans
      (add_le_add (mem_ball.1 hj.1).le (mem_ball.1 (hy _).1).le)
  have hv := fun {ζ : ℂ} (hζ : ζ ∈ S') => h5.tendstoLocallyUniformlyOn.tendsto_at ⟨mem_univ ζ, hζ⟩
  have hwz : ‖(w z).2‖ ≠ 0 := norm_ne_zero_iff.2 (hw' hz)
  have hs : Tendsto s atTop (𝓝 (‖(w' ζ₁).2‖ / ‖(w z).2‖)) := by
    have h6 := ((continuous_snd.norm.tendsto (w z)).comp (hx ζ₁ hζ₁))
    refine (((continuous_snd.norm.tendsto (w' ζ₁)).comp (hv hζ₁)).div h6 hwz).congr' ?_
    filter_upwards [h6.eventually_ne hwz] with j hj
    have h7 : ‖s j • (u (N (φ j)) (b j + ρ j * ζ₁)).2‖ =
        s j * ‖(u (N (φ j)) (b j + ρ j * ζ₁)).2‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hρs j).2.le]
    exact (congrArg (· / ‖(u (N (φ j)) (b j + ρ j * ζ₁)).2‖) h7).trans (mul_div_cancel_right₀ _ hj)
  -- the limit is constant
  have hconst : ∀ ζ ∈ S', w' ζ = scaleFibre (‖(w' ζ₁).2‖ / ‖(w z).2‖) (w z) := fun ζ hζ =>
    tendsto_nhds_unique (hv hζ) (((continuous_fst.tendsto _).comp (hx ζ hζ)).prodMk_nhds
      (hs.smul ((continuous_snd.tendsto _).comp (hx ζ hζ))))
  have h7 : fderivWithin ℝ w' S' ζ₁ = 0 := by
    rw [fderivWithin_congr hconst (hconst ζ₁ hζ₁), fderivWithin_fun_const]
    rfl
  refine zero_ne_one (α := ℝ) (Eq.trans ?_ hζ₁')
  simp [gradientSize, h7]

/-- **Uniform limits of curves are smooth limits.** -/
theorem IsFamily.tendstoSmoothlyOn (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : S = univ ∨ S = upperHalf) {D : Set ℂ} (hD : IsOpen D) {T : ℕ → Target} (hT : ∀ n, T n ∈ 𝒯)
    {u : ℕ → ℂ → Phase}
    (hu : ∀ z ∈ D ∩ S, ∃ r > 0, ∀ᶠ n in atTop, IsCurve (T n).acs L S (ball z r) (u n))
    {w : ℂ → Phase} (hw : ContinuousOn w (D ∩ S)) (hw' : MapsTo w (D ∩ S) punctured)
    (huw : TendstoLocallyUniformlyOn u w atTop (D ∩ S)) :
    TendstoSmoothlyOn S D u w := by
  obtain ⟨hcl, hconv, hSu⟩ := isClosed_convex_uniqueDiffOn hS
  intro k
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz => tendsto_of_subseq_tendsto
    fun ns hns => ?_
  obtain ⟨r₁, hr₁, G, hG⟩ := h.exists_gradientSize_le hL hS hD hT hu hw hw' huw hz
  obtain ⟨r₂, hr₂, hD₂⟩ := Metric.isOpen_iff.1 hD z hz.1
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hrD : ball z r ⊆ D := (ball_subset_ball (min_le_right _ _)).trans hD₂
  have hN : Tendsto (fun j => (ns j).1) atTop atTop := tendsto_fst.comp hns
  have hY : Tendsto (fun j => (ns j).2) atTop (𝓝[D ∩ S] z) := tendsto_snd.comp hns
  obtain ⟨b, hb⟩ := exists_subset_box (isCompact_singleton (x := w z))
    (singleton_subset_iff.2 (hw' hz))
  have hval : ∀ y ∈ ball z r ∩ S, Tendsto (fun j => u (ns j).1 y) atTop (𝓝 (w y)) := fun y hy =>
    (huw.tendsto_at ⟨hrD hy.1, hy.2⟩).comp hN
  have hz' : z ∈ ball z r ∩ S := ⟨mem_ball_self hr, hz.2⟩
  obtain ⟨T', -, w', φ, hφ, -, -, hlim⟩ := h.exists_subseq_isCurve hL hS (D := ball z r) isOpen_ball
    ((convex_ball z r).inter hconv).isPreconnected (T := fun j => T (ns j).1) (fun j => hT _)
    (u := fun j => u (ns j).1) (fun y hy => by
      have hsub : ball y (r - dist y z) ⊆ ball z r₁ :=
        (ball_subset_ball' (by linarith)).trans (ball_subset_ball (min_le_left r₁ r₂))
      exact ⟨r - dist y z, sub_pos.2 hy.1, G, (hN.eventually hG).mono fun n hn =>
        ⟨hn.1.mono isOpen_ball hsub, fun x hx => hn.2 x ⟨hsub hx.1, hx.2⟩⟩⟩) hz'
    (isCompact_box (b + 1)) (box_subset_punctured _)
    ((hval z hz').eventually (box_mem_nhds (hb rfl) (lt_add_one b)))
  have hφ' := hφ.tendsto_atTop
  have heq : EqOn w' w (ball z r ∩ S) := fun y hy =>
    tendsto_nhds_unique (hlim.tendstoLocallyUniformlyOn.tendsto_at hy) ((hval y hy).comp hφ')
  have hmem : ∀ᶠ j in atTop, (ns j).2 ∈ ball z r ∩ S := by
    filter_upwards [hY.eventually (inter_mem_nhdsWithin _ (ball_mem_nhds z hr))] with j hj
    exact ⟨hj.2, hj.1.2⟩
  refine ⟨φ, ?_⟩
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 (hlim k) z hz').comp
    (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
      ⟨(hY.mono_right nhdsWithin_le_nhds).comp hφ', hφ'.eventually hmem⟩))
  have h2 : ∀ᶠ j in atTop, iteratedFDerivWithin ℝ k w' S (ns (φ j)).2 =
      iteratedFDerivWithin ℝ k w S (ns (φ j)).2 := (hφ'.eventually hmem).mono fun j hj => by
    have h3 : w' =ᶠ[𝓝[S] (ns (φ j)).2] w := by
      filter_upwards [inter_mem_nhdsWithin S (isOpen_ball.mem_nhds hj.1)] with y hy
      exact heq ⟨hy.2, hy.1⟩
    exact h3.iteratedFDerivWithin_eq (heq hj) k
  exact Tendsto.congr' (f₁ := fun j => (iteratedFDerivWithin ℝ k w' S (ns (φ j)).2,
    iteratedFDerivWithin ℝ k (u (ns (φ j)).1) S (ns (φ j)).2))
    (h2.mono fun j hj => Prod.ext hj rfl) h1

end KnotContact.Compactness
