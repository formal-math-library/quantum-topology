/-
The limit of a sequence of typical frames with invariant subdomains.
-/
import Canon.Lemmas.Kleinian.Gluing.JoinSetting
import Canon.Lemmas.Kleinian.Gluing.Short.CommonFixedPoint
import Canon.Lemmas.Kleinian.Gluing.Short.Convergence
import Canon.Lemmas.Kleinian.Gluing.Short.FixedPointRigidity
import Canon.Lemmas.Kleinian.Gluing.Short.LimitInvariance

/-!
# No limit transformation fixes a point of the limit domain

Typical frames with loss tending to zero and invariant subdomains through the typical points
converge; in each subdomain two elements that move the typical point boundedly do not commute.
A transformation other than one that is a limit of elements of the groups then has no fixed point
in the limit domain: it would force a common eigenvector on the limits of the two elements.

## Main definitions

* `Kleinian.Gluing.ShortLimit`: the converging data.

## Main results

* `Kleinian.Gluing.ShortLimit.moebiusMap_ne_self`: no fixed point in the limit domain.
-/

open Complex Metric Set Filter Topology MeasureTheory Kleinian.Deformation Kleinian.Univalent
open scoped ENNReal UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The identity coordinate changes nothing. -/
theorem inCoordinate_zero_one (g : SL(2, ℂ)) : inCoordinate 0 1 g = g := by
  obtain ⟨a, b, c, d⟩ := inCoordinate_apply 0 1 g
  refine Hyperbolic.Jorgensen.ext_two ?_ ?_ ?_ ?_ <;> simp [a, b, c, d, fixedPolynomial]

/-- Local uniform convergence passes to smaller filters. -/
theorem tendstoLocallyUniformlyOn_mono_filter {ι : Type*} {l l' : Filter ι} {k : ι → ℂ → ℂ}
    {K : ℂ → ℂ} {s : Set ℂ} (h : TendstoLocallyUniformlyOn k K l s) (hl : l' ≤ l) :
    TendstoLocallyUniformlyOn k K l' s := fun u hu x hx =>
  let ⟨t, ht, he⟩ := h u hu x hx
  ⟨t, ht, he.filter_mono hl⟩

/-- A limit along a filter finer than `atTop` is one along a subsequence. -/
theorem exists_subseq_tendsto_matrix {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {g : ℕ → SL(2, ℂ)} {M : SL(2, ℂ)} (h : Tendsto g l (𝓝 M)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (g ∘ ns) atTop (𝓝 M) := by
  have hent : ∀ i j, Tendsto (fun n => g n i j) l (𝓝 (M i j)) := fun i j =>
    ((show Continuous fun h : SL(2, ℂ) => h i j from
      continuous_induced_dom.matrix_elem i j).tendsto M).comp h
  obtain ⟨ns, hns, hnear⟩ := extraction_forall_of_frequently (P := fun m n =>
      ∀ i j, dist (g n i j) (M i j) < 1 / ((m : ℝ) + 1)) fun m => by
    have hm : ∀ᶠ n in l, ∀ i j, dist (g n i j) (M i j) < 1 / ((m : ℝ) + 1) :=
      eventually_all.2 fun i => eventually_all.2 fun j =>
        (hent i j).eventually (ball_mem_nhds _ (by positivity))
    exact hm.frequently.filter_mono hl
  have hto : ∀ i j, Tendsto (fun n => g (ns n) i j) atTop (𝓝 (M i j)) := fun i j =>
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hnear n i j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨ns, hns, Hyperbolic.Jorgensen.tendsto_of_entries (hto 0 0) (hto 0 1) (hto 1 0) (hto 1 1)⟩

/-- Converging typical frames with invariant subdomains: `k n` is the chart of the subdomain,
`f n` that of the domain, and `a n`, `b n` do not commute and move the base point at most `L`. -/
structure ShortLimit (C : ℝ → ℝ) (η : ℕ → ℝ) (L : ℝ) (Γ G : ℕ → Subgroup SL(2, ℂ))
    [∀ n, MulAction (G n) ℍ] (k f φ μ : ℕ → ℂ → ℂ) (K F Φ : ℂ → ℂ) (a b : ∀ n, G n) : Prop where
  /-- The groups are discrete. -/
  discrete : ∀ n, DiscreteTopology (Γ n)
  /-- They are torsion free. -/
  torsionFree : ∀ n, ∀ g ∈ Γ n, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1
  /-- The groups of the subdomains are subgroups. -/
  le : ∀ n, G n ≤ Γ n
  /-- The subdomains are invariant discs. -/
  disc : ∀ n, InvariantDisc (G n) (k n)
  /-- They pass through the typical points. -/
  chart_zero : ∀ n, k n 0 = 0
  /-- They lie in the domains. -/
  image_subset : ∀ n, k n '' ball 0 1 ⊆ f n '' ball 0 1
  /-- The frames are typical. -/
  frame : ∀ n, TypicalFrame C (η n) (Γ n) (f n) (φ n) (μ n)
  /-- The loss bounds are not negative. -/
  eta_nonneg : ∀ n, 0 ≤ η n
  /-- The loss bounds tend to zero. -/
  tendsto_eta : Tendsto η atTop (𝓝 0)
  /-- The charts of the subdomains converge. -/
  tendsto_chart : TendstoLocallyUniformlyOn k K atTop (ball 0 1)
  /-- The limit is injective. -/
  injOn_chart : InjOn K (ball 0 1)
  /-- The charts of the domains converge. -/
  tendsto_domain : TendstoLocallyUniformlyOn f F atTop (ball 0 1)
  /-- The limit is injective. -/
  injOn_domain : InjOn F (ball 0 1)
  /-- The limit differential is holomorphic on the limit domain. -/
  differentiableOn : DifferentiableOn ℂ Φ (F '' ball 0 1)
  /-- The differentials converge continuously. -/
  tendsto_form : ∀ z ∈ F '' ball 0 1,
    Tendsto (fun p : ℕ × ℂ => φ p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (Φ z))
  /-- Two elements do not commute and move the base point boundedly. -/
  pair : ∀ n, dist UpperHalfPlane.I (a n • UpperHalfPlane.I) ≤ L ∧
    dist UpperHalfPlane.I (b n • UpperHalfPlane.I) ≤ L ∧ ¬Commute (a n) (b n)

namespace ShortLimit

variable {C : ℝ → ℝ} {η : ℕ → ℝ} {L : ℝ} {Γ G : ℕ → Subgroup SL(2, ℂ)}
  [∀ n, MulAction (G n) ℍ] {k f φ μ : ℕ → ℂ → ℂ} {K F Φ : ℂ → ℂ} {a b : ∀ n, G n}

/-- Elements that move the base point boundedly have bounded entries. -/
theorem exists_entries_le (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) (R : ℝ) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ g : G n, dist UpperHalfPlane.I (g • UpperHalfPlane.I) ≤ R →
      ∀ i j, ‖(g : SL(2, ℂ)) i j‖ ≤ B := by
  obtain ⟨B, η₀, hη₀, hB⟩ := exists_entries_le_of_frame C (Real.tanh_lt_one (R / 2))
  refine ⟨B, (h.tendsto_eta.eventually (ge_mem_nhds hη₀)).mono fun n hn g hg => ?_⟩
  exact hB (η n) _ (f n) (k n) (φ n) (μ n) g hn (h.eta_nonneg n) (h.frame n) (h.le n g.2)
    (h.disc n).differentiableOn (h.disc n).injOn (h.chart_zero n) (h.image_subset n)
    (fun ζ hζ => (h.disc n).den_ne_zero g ζ hζ) ((h.disc n).image_eq g)
    ⟨discCoord UpperHalfPlane.I (g • UpperHalfPlane.I), norm_discCoord_le hg, by
      rw [(h.disc n).apply_smul]; simp [discCoord]⟩

/-- Along an ultrafilter elements that move the base point boundedly have limit transformations. -/
theorem exists_limit (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {g : ∀ n, G n} {R : ℝ}
    (hg : ∀ᶠ n in (l : Filter ℕ), dist UpperHalfPlane.I (g n • UpperHalfPlane.I) ≤ R) :
    ∃ M : SL(2, ℂ), Tendsto (fun n => (g n : SL(2, ℂ))) l (𝓝 M) ∧ ∀ τ : ℍ, ∃ τ' : ℍ,
      Tendsto (fun n => g n • τ) l (𝓝 τ') ∧
      M 1 0 * K (discCoord UpperHalfPlane.I τ) + M 1 1 ≠ 0 ∧
      moebiusMap M (K (discCoord UpperHalfPlane.I τ)) = K (discCoord UpperHalfPlane.I τ') := by
  obtain ⟨B, hB⟩ := h.exists_entries_le R
  exact exists_limit_transformation h.disc (tendstoLocallyUniformlyOn_mono_filter h.tendsto_chart hl)
    (((hB.filter_mono hl).and hg).mono fun n hn => hn.1 (g n) hn.2) hg

/-- The limit chart is holomorphic. -/
theorem differentiableOn_chart (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) :
    DifferentiableOn ℂ K (ball 0 1) :=
  h.tendsto_chart.differentiableOn (.of_forall fun n => (h.disc n).differentiableOn) isOpen_ball

/-- The limit of the charts of the domains is holomorphic. -/
theorem differentiableOn_domain (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) :
    DifferentiableOn ℂ F (ball 0 1) :=
  h.tendsto_domain.differentiableOn (.of_forall fun n => (h.frame n).differentiableOn_chart)
    isOpen_ball

/-- The limit charts send the centre to the typical point. -/
theorem chart_zero_eq (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) : K 0 = 0 ∧ F 0 = 0 :=
  ⟨tendsto_nhds_unique (h.tendsto_chart.tendsto_at (mem_ball_self one_pos))
    (tendsto_const_nhds.congr fun n => (h.chart_zero n).symm),
  tendsto_nhds_unique (h.tendsto_domain.tendsto_at (mem_ball_self one_pos))
    (tendsto_const_nhds.congr fun n => (h.frame n).chart_zero.symm)⟩

/-- The limit subdomain lies in the limit domain. -/
theorem image_subset_image (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) :
    K '' ball 0 1 ⊆ F '' ball 0 1 := by
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
  choose v hv hfv using fun n => exists_eq_of_image_subset (h.frame n).differentiableOn_chart
    (h.frame n).injOn_chart (h.disc n).differentiableOn
    ((h.chart_zero n).trans (h.frame n).chart_zero.symm) (h.image_subset n) hu1
  obtain ⟨v₀, hv₀, ns, hns, hlim⟩ := (isCompact_closedBall (0 : ℂ) ‖u‖).tendsto_subseq
    fun n => mem_closedBall_zero_iff.2 (hv n)
  have hsub := closedBall_subset_ball (x := (0 : ℂ)) hu1
  refine ⟨v₀, hsub hv₀, tendsto_nhds_unique ?_
    ((h.tendsto_chart.tendsto_at hu).comp hns.tendsto_atTop)⟩
  refine Tendsto.congr (fun n => hfv (ns n)) ?_
  exact TendstoLocallyUniformlyOn.tendsto_comp (F := fun n => f (ns n))
    (fun U hU x hx => let ⟨t, ht, he⟩ := h.tendsto_domain U hU x hx
      ⟨t, ht, hns.tendsto_atTop.eventually he⟩)
    (h.differentiableOn_domain.continuousOn.continuousWithinAt (hsub hv₀)) (hsub hv₀)
    (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n =>
      hsub (mem_closedBall_zero_iff.2 (hv (ns n)))⟩)

/-- Near each point of the limit domain the differentials are eventually holomorphic and their
loss tends to zero. -/
theorem exists_loss_tendsto (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) {z : ℂ}
    (hz : z ∈ F '' ball 0 1) :
    ∃ ρ > 0, (∀ᶠ n in atTop, DifferentiableOn ℂ (φ n) (ball z ρ)) ∧ Tendsto (fun n =>
      ∫⁻ w in ball z ρ, ENNReal.ofReal (‖φ n w‖ - (μ n w * φ n w).re)) atTop (𝓝 0) := by
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨r, hvr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hv)
  have hd : 0 < ‖deriv F v‖ := norm_pos_iff.2 (StableMappingClass.Moduli.deriv_ne_zero_of_injOn
    isOpen_ball h.differentiableOn_domain h.injOn_domain hv)
  have hderiv : Tendsto (fun n => (r - ‖v‖) * ‖deriv (f n) v‖ / 320) atTop
      (𝓝 ((r - ‖v‖) * ‖deriv F v‖ / 320)) :=
    ((((h.tendsto_domain.deriv (.of_forall fun n => (h.frame n).differentiableOn_chart)
      isOpen_ball).tendsto_at hv).norm).const_mul _).div_const _
  set ρ := (r - ‖v‖) * ‖deriv F v‖ / 320 / 3 with hρ
  have hρ0 : 0 < ρ := by have := sub_pos.2 hvr; positivity
  have hsub : ∀ᶠ n in atTop, ball (F v) ρ ⊆ f n '' ball 0 r := by
    filter_upwards [(h.tendsto_domain.tendsto_at hv).eventually (ball_mem_nhds _ hρ0),
      hderiv.eventually (lt_mem_nhds (show 2 * ρ < (r - ‖v‖) * ‖deriv F v‖ / 320 by
        rw [hρ] at hρ0 ⊢; linarith))] with n hn hn' w hw
    have hball : ball v (r - ‖v‖) ⊆ ball 0 r := ball_subset_ball' (by simp)
    have hb1 : ball v (r - ‖v‖) ⊆ ball 0 1 := hball.trans (ball_subset_ball hr1.le)
    refine image_mono hball (ball_subset_image ((h.frame n).differentiableOn_chart.mono hb1)
      ((h.frame n).injOn_chart.mono hb1) ?_)
    simp only [mem_ball] at hn hw ⊢
    linarith [dist_triangle w (F v) (f n v), dist_comm (f n v) (F v)]
  refine ⟨ρ, hρ0, hsub.mono fun n hn => (h.frame n).differentiableOn.mono
    (hn.trans (image_mono (ball_subset_ball hr1.le))), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun n => ENNReal.ofReal (C r * η n))
    (by simpa using ENNReal.tendsto_ofReal (h.tendsto_eta.const_mul (C r)))
    (.of_forall fun n => zero_le)
    (hsub.mono fun n hn => (lintegral_mono_set hn).trans ((h.frame n).loss_le r hr1))

/-- The limit differential is one at the typical point. -/
theorem form_zero (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) : Φ 0 = 1 :=
  tendsto_nhds_unique ((h.tendsto_form 0 ⟨0, mem_ball_self one_pos, h.chart_zero_eq.2⟩).comp
      (tendsto_id.prodMk tendsto_const_nhds))
    (tendsto_const_nhds.congr fun n => ((h.frame n).apply_zero).symm)

/-- The limit differential is pulled back to a multiple by limits of elements of the groups. -/
theorem exists_pullback (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {x : ℕ → SL(2, ℂ)} (hx : ∀ n, x n ∈ Γ n) {M : SL(2, ℂ)}
    (hM : Tendsto x l (𝓝 M)) {q : ℂ} (hq : q ∈ F '' ball 0 1) (hden : M 1 0 * q + M 1 1 ≠ 0)
    (hMq : moebiusMap M q ∈ F '' ball 0 1) :
    ∃ t : ℂ, ∀ᶠ z in 𝓝 q, Φ (moebiusMap M z) * moebiusDeriv M z ^ 2 = t * Φ z := by
  obtain ⟨ns, hns, hlim⟩ := exists_subseq_tendsto_matrix hl hM
  refine exists_pullback_eventually_eq_mul (φ := fun n => φ (ns n)) (μ := fun n => μ (ns n))
    (isOpen_image_ball h.differentiableOn_domain h.injOn_domain)
    ((convex_ball 0 1).isPreconnected.image F h.differentiableOn_domain.continuousOn)
    h.differentiableOn (fun z hz w hw => (h.tendsto_form z hz).comp (hns.tendsto_atTop.prodMk hw))
    (fun z hz => ?_) (fun n => (h.frame (ns n)).measurable)
    (fun n => (h.frame (ns n)).norm_coefficient_le)
    (fun n => (h.frame (ns n)).invariant _ (hx (ns n))) hlim hq hden hMq
  obtain ⟨ρ, hρ, h1, h2⟩ := h.exists_loss_tendsto hz
  exact ⟨ρ, hρ, hns.tendsto_atTop.eventually h1, h2.comp hns.tendsto_atTop⟩

/-- **No fixed point.**  A limit other than one of elements of the groups fixes no point of the
limit domain. -/
theorem moebiusMap_ne_self (h : ShortLimit C η L Γ G k f φ μ K F Φ a b) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {x : ℕ → SL(2, ℂ)} (hx : ∀ n, x n ∈ Γ n) {M : SL(2, ℂ)}
    (hM : Tendsto x l (𝓝 M)) (h1 : M ≠ 1) {p : ℂ} (hp : p ∈ F '' ball 0 1)
    (hden : M 1 0 * p + M 1 1 ≠ 0) : moebiusMap M p ≠ p := by
  intro hfix
  have := h.discrete
  obtain ⟨A, hA, hA'⟩ := h.exists_limit hl (.of_forall fun n => (h.pair n).1)
  obtain ⟨B, hB, hB'⟩ := h.exists_limit hl (.of_forall fun n => (h.pair n).2.1)
  have hcoord : ∀ {y : ℕ → SL(2, ℂ)} {Y : SL(2, ℂ)}, Tendsto y l (𝓝 Y) →
      Tendsto (fun n => inCoordinate ((fun _ => 0) n) ((fun _ => 1) n) (y n)) l (𝓝 Y) :=
    fun {y Y} hy => hy.congr fun n => (inCoordinate_zero_one (y n)).symm
  have hnc : ¬∀ᶠ n in (l : Filter ℕ), Commute (a n : SL(2, ℂ)) (b n : SL(2, ℂ)) := fun hc => by
    obtain ⟨n, hn⟩ := hc.exists
    exact (h.pair n).2.2 ((commute_map_iff (f := (G n).subtype) (G n).subtype_injective).1 hn)
  -- no power of the limit is one
  have htors : ∀ m : ℕ, 0 < m → M ^ m ≠ 1 := by
    intro m hm hMm
    have hxm : Tendsto (fun n => x n ^ m) l (𝓝 1) := by
      rw [← hMm]; exact hM.pow m
    have hx1 : ∀ᶠ n in (l : Filter ℕ), x n ≠ 1 :=
      hM.eventually (isOpen_ne.mem_nhds h1)
    have key : ∀ {y : ℕ → SL(2, ℂ)} {Y : SL(2, ℂ)}, Tendsto y l (𝓝 Y) → (∀ n, y n ∈ Γ n) →
        ∀ᶠ n in (l : Filter ℕ), Commute (x n ^ m) (y n) := fun {y Y} hy hyΓ =>
      eventually_commute_of_scalar h.torsionFree (fun n => (Γ n).pow_mem (hx n) m) hyΓ
        (hcoord hxm) (hcoord hy) (a := 1) (by simp)
    refine hnc ?_
    filter_upwards [key hA fun n => h.le n (a n).2, key hB fun n => h.le n (b n).2, hx1]
      with n hn hn' hn1
    have hne : x n ^ m ≠ 1 := fun e => hn1 (h.torsionFree n _ (hx n) m hm e)
    exact Hyperbolic.commute_of_commute_of_ne hne
      (fun e => hne (h.torsionFree n _ ((Γ n).pow_mem (hx n) m) 2 two_pos (by simp [e]))) hn hn'
  -- the fixed point gives the limits of the pair a common eigenvector
  have hO := isOpen_image_ball h.differentiableOn_domain h.injOn_domain
  have h0 : (0 : ℂ) ∈ F '' ball 0 1 := ⟨0, mem_ball_self one_pos, h.chart_zero_eq.2⟩
  obtain ⟨t, ht⟩ := h.exists_pullback hl hx hM hp hden (by rwa [hfix])
  obtain ⟨v, hv, -, hN⟩ := exists_common_eigenvector_of_fixedPoint hO
    ((convex_ball 0 1).isPreconnected.image F h.differentiableOn_domain.continuousOn)
    h.differentiableOn ⟨0, h0, by rw [h.form_zero]; exact one_ne_zero⟩ htors hp hden hfix ht
  have heig : ∀ {g : ∀ n, G n} {Y : SL(2, ℂ)}, Tendsto (fun n => (g n : SL(2, ℂ))) l (𝓝 Y) →
      (∀ τ : ℍ, ∃ τ' : ℍ, Tendsto (fun n => g n • τ) l (𝓝 τ') ∧
        Y 1 0 * K (discCoord UpperHalfPlane.I τ) + Y 1 1 ≠ 0 ∧
        moebiusMap Y (K (discCoord UpperHalfPlane.I τ)) = K (discCoord UpperHalfPlane.I τ')) →
      ∃ c : ℂ, Y.val.mulVec v = c • v := by
    intro g Y hY hY'
    obtain ⟨τ', -, hd, he⟩ := hY' UpperHalfPlane.I
    have hK0 : K (discCoord UpperHalfPlane.I UpperHalfPlane.I) = 0 := by
      simpa [discCoord] using h.chart_zero_eq.1
    rw [hK0] at hd he
    have hmem : moebiusMap Y 0 ∈ F '' ball 0 1 :=
      he ▸ h.image_subset_image (mem_image_of_mem K (discCoord_mem_ball _ τ'))
    obtain ⟨t', ht'⟩ := h.exists_pullback hl (fun n => h.le n (g n).2) hY h0 hd hmem
    exact hN Y 0 t' h0 hd hmem ht'
  obtain ⟨α, hα⟩ := heig hA hA'
  obtain ⟨β, hβ⟩ := heig hB hB'
  exact hnc (eventually_commute_of_eigenvector h.torsionFree (fun n => h.le n (a n).2)
    (fun n => h.le n (b n).2) (hcoord hA) (hcoord hB) hv hα hβ)

end ShortLimit

end Kleinian.Gluing
