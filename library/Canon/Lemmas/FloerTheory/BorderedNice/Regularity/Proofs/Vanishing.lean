/-
The velocity of maps of a cell at the complex structure.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Proofs.DiscEstimate

/-!
# The velocity of the maps of a cell

Let maps of a cell for structures nearer the complex one than the time have a velocity at the map
for the complex structure, locally uniformly.  Over small circles about a point its real part has
integral zero, so it is zero; then over arcs the imaginary part does not change along the radii,
so the velocity is a constant imaginary number.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_velocity_eq`: the velocity.
-/

open Set Filter Metric MeasureTheory Asymptotics HeegaardFloer BorderedFloer
open scoped Real Topology Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedNice.Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)
  {j : H.StructureFamily} {f₀ : H.Surface → ℂ} {K : ℝ → H.StructureFamily}
  {f : ℝ → H.Surface → ℂ} {ε : ℝ → ℝ}

/-- A family with a limit at a point is within any number of it near the point, at small times. -/
theorem eventually_forall_near {g : ℝ × H.Surface → ℂ} {a : H.Surface} {h : ℂ}
    (hg : Tendsto g (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 a) (𝓝 h)) {η : ℝ} (hη : 0 < η) :
    ∃ O ∈ 𝓝 a, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ b ∈ O, ‖g (s, b) - h‖ < η := by
  obtain ⟨A, hA, O, hO, hAO⟩ := mem_prod_iff.1 (hg (ball_mem_nhds h hη))
  exact ⟨O, hO, mem_of_superset hA fun s hs b hb => mem_ball_iff_norm.1 (hAO ⟨hs, hb⟩)⟩

/-- An integral within `η` per unit of length of a constant. -/
theorem abs_integral_sub_le {g : ℝ → ℝ} {a b c η : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (h : ∀ t ∈ Icc a b, |g t - c| ≤ η) :
    |(∫ t in a..b, g t) - (b - a) * c| ≤ (b - a) * η := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (C := η) (a := a) (b := b)
    (f := fun t => g t - c) fun t ht => h t (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at ht))
  rwa [intervalIntegral.integral_sub hg intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, abs_of_nonneg (sub_nonneg.2 hab), Real.norm_eq_abs, mul_comm η] at this

/-- The circles of small radius are near the centre of a model. -/
theorem ConformalModel.exists_radius_near {C : Cell H x y ρs n} {a₀ : H.Surface}
    (M : C.ConformalModel a₀) {O : Set H.Surface} (hO : O ∈ 𝓝 a₀) {R : ℝ} (hR : 0 < R) :
    ∃ r, 0 < r ∧ r ≤ R ∧ r < 1 ∧ ∀ t, M.map (circleMap 0 r t) ∈ O := by
  have hc : ContinuousAt M.map 0 :=
    M.continuousOn.continuousAt (closedBall_mem_nhds 0 one_pos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (M.map_zero.symm ▸ hO))
  refine ⟨min R (min (δ / 2) (1 / 2)), lt_min hR (lt_min (half_pos hδ) one_half_pos),
    min_le_left _ _, (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt one_half_lt_one),
    fun t => hball ?_⟩
  rw [mem_ball_zero_iff, norm_circleMap_zero,
    abs_of_pos (lt_min hR (lt_min (half_pos hδ) one_half_pos))]
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)

/-- A circle of radius in `[0, 1)` lies in the open disc. -/
theorem circleMap_mem_ball_of_lt {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℝ) :
    circleMap (0 : ℂ) r t ∈ ball (0 : ℂ) 1 :=
  circleMap_mem_ball_one (by rwa [abs_of_nonneg h0]) t

variable {C}

/-- The difference quotient read in a model is continuous. -/
theorem continuousOn_quotient (hf₀ : C.IsDiscMap j f₀) {a₀ : H.Surface}
    (M : C.ConformalModel a₀) {s : ℝ} (hs : C.IsDiscMap (K s) (f s)) :
    ContinuousOn (fun w => (f s (M.map w) - f₀ (M.map w)) / (s : ℂ)) (ball 0 1) :=
  ((hs.smooth.continuousOn.sub hf₀.smooth.continuousOn).div_const _).comp
    (M.continuousOn.mono ball_subset_closedBall) fun _ hw => M.map_mem hw

variable (hf₀ : C.IsDiscMap j f₀)
  (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), (show ℂ from j s a v) = Complex.I * v)
  (hf : ∀ᶠ s in 𝓝[≠] (0 : ℝ), C.IsDiscMap (K s) (f s) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ (a : H.Surface) (v : ℂ), ‖(show ℂ from K s t a v) - Complex.I * v‖ ≤ ε s * ‖v‖)
  (hε : ε =o[𝓝[≠] (0 : ℝ)] fun s : ℝ => s) (hε0 : ∀ s, 0 ≤ ε s)
include hf₀ hj hf hε hε0

omit hf₀ hj hε0 in
/-- At small times the structures are near the complex one and their distance is small beside the
time. -/
theorem eventually_small : Tendsto (fun s => ε s / |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 ∧ ε s ≤ 1 / 8 ∧ C.IsDiscMap (K s) (f s) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ),
        ‖(show ℂ from K s t a v) - Complex.I * v‖ ≤ ε s * ‖v‖ := by
  have hεt : Tendsto ε (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hε.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨squeeze_zero_norm (fun s => le_of_eq ?_)
    (by simpa using hε.tendsto_div_nhds_zero.norm), ?_⟩
  · simp
  · filter_upwards [hf, hεt.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
      self_mem_nhdsWithin] with s h1 h2 h3 using ⟨h3, h2, h1⟩

variable {h : H.Surface → ℂ}
  (hh : ∀ a ∈ C.param '' ball 0 1, Tendsto
    (fun p : ℝ × H.Surface => (f p.1 p.2 - f₀ p.2) / (p.1 : ℂ)) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 a) (𝓝 (h a)))
include hh

/-- **The real part of the velocity is zero.** -/
theorem velocity_re_eq_zero {a : H.Surface} (ha : a ∈ C.param '' ball 0 1) : (h a).re = 0 := by
  obtain ⟨hεs, hf'⟩ := eventually_small hf hε
  set g : ℝ × H.Surface → ℂ := fun p => (f p.1 p.2 - f₀ p.2) / (p.1 : ℂ) with hg
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
  rw [zero_add]
  obtain ⟨M⟩ := C.exists_conformalModel ha
  obtain ⟨L, hL0, hL⟩ := M.exists_average_bound hf₀ hj
  obtain ⟨O, hO, hOev⟩ := eventually_forall_near (hh a ha) (half_pos hη)
  obtain ⟨r, hr, -, hr1, hrO⟩ := M.exists_radius_near hO one_pos
  have hzero : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ε s / |s| * (L / r) < π * η := by
    refine (Tendsto.eventually ?_ (eventually_lt_nhds (mul_pos Real.pi_pos hη)))
    simpa using hεs.mul_const (L / r)
  obtain ⟨s, ⟨hs0, hs8, hsf, hsK⟩, hsO, hsz⟩ := (hf'.and (hOev.and hzero)).exists
  have hint := (hL (K s) (f s) (ε s) hsf (hε0 s) hs8 hsK).1 r hr hr1
  have hI : |∫ t in -π..π, (g (s, M.map (circleMap 0 r t))).re| ≤ ε s / |s| * (L / r) := by
    simp only [hg, Complex.div_ofReal_re, intervalIntegral.integral_div, abs_div]
    rw [div_le_iff₀ (abs_pos.2 hs0)]
    refine hint.trans (le_of_eq ?_)
    field_simp
  have hc := abs_integral_sub_le (g := fun t => (g (s, M.map (circleMap 0 r t))).re)
    (c := (h a).re) (η := η / 2) (by linarith [Real.pi_pos] : -π ≤ π)
    ((Complex.continuous_re.comp ((continuousOn_quotient hf₀ M hsf).comp_continuous
      (continuous_circleMap 0 r)
      (circleMap_mem_ball_of_lt hr.le hr1))).intervalIntegrable _ _) fun t _ => by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (hsO _ (hrO t)).le
  have h3 := abs_sub_abs_le_abs_sub ((π - -π) * (h a).re)
    (∫ t in -π..π, (g (s, M.map (circleMap 0 r t))).re)
  rw [abs_sub_comm, abs_mul, abs_of_pos (show (0 : ℝ) < π - -π by linarith [Real.pi_pos])] at h3
  nlinarith [Real.pi_pos]

/-- **The imaginary part of the velocity is the same at two points.** -/
theorem velocity_im_eq {a₀ a : H.Surface} (ha₀ : a₀ ∈ C.param '' ball 0 1)
    (ha : a ∈ C.param '' ball 0 1) : (h a).im = (h a₀).im := by
  have hre : ∀ b ∈ C.param '' ball 0 1, (h b).re = 0 :=
    fun b hb => velocity_re_eq_zero hf₀ hj hf hε hε0 hh hb
  obtain ⟨hεs, hf'⟩ := eventually_small hf hε
  set g : ℝ × H.Surface → ℂ := fun p => (f p.1 p.2 - f₀ p.2) / (p.1 : ℂ) with hg
  obtain ⟨M⟩ := C.exists_conformalModel ha₀
  obtain ⟨z, hz, rfl⟩ : a ∈ M.map '' ball 0 1 := M.image_ball.symm ▸ ha
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [M.map_zero]
  set R := ‖z‖
  have hR0 : 0 < R := norm_pos_iff.2 hz0
  have hR1 : R < 1 := mem_ball_zero_iff.1 hz
  set t₀ := Complex.arg z
  have hz' : circleMap 0 R t₀ = z := by simp [circleMap, R, t₀, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨L, hL0, hL⟩ := M.exists_average_bound hf₀ hj
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => ?_))
  rw [zero_add]
  obtain ⟨O₁, hO₁, hO₁ev⟩ := eventually_forall_near (hh _ (M.map_mem hz))
    (show 0 < η / 4 by linarith)
  obtain ⟨O₀, hO₀, hO₀ev⟩ := eventually_forall_near (hh _ ha₀) (show 0 < η / 4 by linarith)
  obtain ⟨r, hr, hrR, hr1, hrO⟩ := M.exists_radius_near hO₀ hR0
  -- a short arc about the point
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1
    (((M.continuousOn.continuousAt (closedBall_mem_nhds_of_mem hz)).comp_of_eq
      (continuous_circleMap (0 : ℂ) R).continuousAt hz').preimage_mem_nhds
        (show O₁ ∈ 𝓝 (M.map (circleMap 0 R t₀)) by rwa [hz']))
  set p := max (-π) (t₀ - δ / 2)
  set q := min π (t₀ + δ / 2)
  have ht₀ := Complex.arg_mem_Ioc z
  have hpq : p < q := by
    simp only [p, q, max_lt_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ht₀.1, ht₀.2, Real.pi_pos]
  have harc : ∀ t ∈ Icc p q, M.map (circleMap 0 R t) ∈ O₁ := fun t ht => hδO (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have := (le_max_right (-π) (t₀ - δ / 2)).trans ht.1
    have := ht.2.trans (min_le_right π (t₀ + δ / 2))
    constructor <;> linarith)
  -- the real part on the two radii
  have hK : IsCompact (((fun ρt : ℝ × ℝ => M.map (circleMap 0 ρt.1 ρt.2)) '' Icc r R ×ˢ {p, q})) :=
    (isCompact_Icc.prod (toFinite {p, q}).isCompact).image_of_continuousOn
      (M.continuousOn.comp (by unfold circleMap; fun_prop) fun x hx => ball_subset_closedBall
        (circleMap_mem_ball_of_lt (hr.le.trans hx.1.1) (hx.1.2.trans_lt hR1) x.2))
  set κ := (q - p) * (η / 4) * r / (4 * R)
  have hκ : 0 < κ := div_pos (mul_pos (mul_pos (sub_pos.2 hpq) (by linarith)) hr) (by linarith)
  have hray : {ab : ℝ × H.Surface | |(g ab).re| < κ} ∈ 𝓝[≠] (0 : ℝ) ×ˢ
      𝓝ˢ ((fun ρt : ℝ × ℝ => M.map (circleMap 0 ρt.1 ρt.2)) '' Icc r R ×ˢ {p, q}) := by
    refine hK.mem_prod_nhdsSet_of_forall fun b hb => ?_
    obtain ⟨x, hx, rfl⟩ := hb
    have hb := M.map_mem (circleMap_mem_ball_of_lt (hr.le.trans hx.1.1) (hx.1.2.trans_lt hR1) x.2)
    have := (Complex.continuous_re.tendsto _).comp (hh _ hb)
    rw [hre _ hb] at this
    exact (this.abs.eventually (eventually_lt_nhds (by rwa [abs_zero])))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hray
  have hsmall : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ε s / |s| * (L / r) < (q - p) * (η / 4) := by
    refine Tendsto.eventually ?_
      (eventually_lt_nhds (mul_pos (sub_pos.2 hpq) (by linarith)))
    simpa using hεs.mul_const (L / r)
  obtain ⟨s, ⟨hs0, hs8, hsf, hsK⟩, hs₁, hs₀, hsA, hss⟩ :=
    (hf'.and (hO₁ev.and (hO₀ev.and ((show ∀ᶠ s in _, s ∈ A from hA).and hsmall)))).exists
  have hint := (hL (K s) (f s) (ε s) hsf (hε0 s) hs8 hsK).2 r R hr hrR hR1 p q (le_max_left _ _)
    hpq.le (min_le_left _ _)
  set g' : ℂ → ℂ := fun w => g (s, M.map w)
  have hI : |(∫ t in p..q, ((g' (circleMap 0 R t)).im - (g' (circleMap 0 r t)).im)) +
      ∫ ρ in r..R, ρ⁻¹ * ((g' (circleMap 0 ρ q)).re - (g' (circleMap 0 ρ p)).re)| ≤
        ε s / |s| * (L / r) := by
    simp only [g', hg, Complex.div_ofReal_re, Complex.div_ofReal_im, div_sub_div_same,
      ← mul_div_assoc, intervalIntegral.integral_div, ← add_div, abs_div]
    rw [div_le_iff₀ (abs_pos.2 hs0)]
    refine hint.trans (le_of_eq ?_)
    field_simp
  have hradii : |∫ ρ in r..R, ρ⁻¹ * ((g' (circleMap 0 ρ q)).re - (g' (circleMap 0 ρ p)).re)| ≤
      (q - p) * (η / 4) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := r⁻¹ * (2 * κ)) (a := r)
      (b := R) (f := fun ρ => ρ⁻¹ * ((g' (circleMap 0 ρ q)).re - (g' (circleMap 0 ρ p)).re))
      fun ρ hρ => by
        rw [uIoc_of_le hrR] at hρ
        have hρ' : ρ ∈ Icc r R := Ioc_subset_Icc_self hρ
        have h1 : |(g' (circleMap 0 ρ q)).re| < κ :=
          hAB (mk_mem_prod hsA (subset_of_mem_nhdsSet hB
            (mem_image_of_mem _ (show (ρ, q) ∈ Icc r R ×ˢ {p, q} from ⟨hρ', .inr rfl⟩))))
        have h2 : |(g' (circleMap 0 ρ p)).re| < κ :=
          hAB (mk_mem_prod hsA (subset_of_mem_nhdsSet hB
            (mem_image_of_mem _ (show (ρ, p) ∈ Icc r R ×ˢ {p, q} from ⟨hρ', .inl rfl⟩))))
        rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (hr.trans hρ.1), Real.norm_eq_abs]
        exact mul_le_mul (inv_anti₀ hr hρ.1.le)
          ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs] at hb
    refine hb.trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 hrR)]
    calc r⁻¹ * (2 * κ) * (R - r) ≤ r⁻¹ * (2 * κ) * R := by
          gcongr
          linarith
      _ = (q - p) * (η / 4) / 2 := by simp only [κ]; field_simp; ring
      _ ≤ (q - p) * (η / 4) := half_le_self (mul_nonneg (sub_nonneg.2 hpq.le) (by linarith))
  have hci : ∀ ρ, 0 ≤ ρ → ρ < 1 → IntervalIntegrable
      (fun t => (g' (circleMap 0 ρ t)).im) volume p q := fun ρ h0 h1 =>
    (Complex.continuous_im.comp ((continuousOn_quotient hf₀ M hsf).comp_continuous
      (continuous_circleMap 0 ρ)
      (circleMap_mem_ball_of_lt h0 h1))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hci R hR0.le hR1) (hci r hr.le hr1)] at hI
  have h1 := abs_integral_sub_le (c := (h (M.map z)).im) (η := η / 4) hpq.le (hci R hR0.le hR1)
    fun t ht => by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hs₁ _ (harc t ht)).le
  have h0 := abs_integral_sub_le (c := (h a₀).im) (η := η / 4) hpq.le (hci r hr.le hr1)
    fun t _ => by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hs₀ _ (hrO t)).le
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hpq)
  rw [← abs_of_pos (sub_pos.2 hpq), ← abs_mul, abs_of_pos (sub_pos.2 hpq)]
  rw [abs_le] at hI hradii h1 h0 ⊢
  constructor <;> nlinarith

omit hh in
/-- **The velocity is a constant imaginary number.** -/
theorem exists_velocity_eq
    (hlim : ∀ a ∈ C.param '' ball 0 1, ∃ h : ℂ, Tendsto
      (fun p : ℝ × H.Surface => (f p.1 p.2 - f₀ p.2) / (p.1 : ℂ)) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 a) (𝓝 h)) :
    ∃ θ : ℝ, ∀ a ∈ C.param '' ball 0 1, Tendsto
      (fun p : ℝ × H.Surface => (f p.1 p.2 - f₀ p.2) / (p.1 : ℂ)) (𝓝[≠] (0 : ℝ) ×ˢ 𝓝 a)
        (𝓝 ((θ : ℂ) * Complex.I)) := by
  choose! h hh using hlim
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∈ C.param '' ball 0 1 :=
    ⟨_, mem_image_of_mem _ (mem_ball_self one_pos)⟩
  refine ⟨(h a₀).im, fun a ha => ?_⟩
  have e : h a = ((h a₀).im : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [velocity_re_eq_zero hf₀ hj hf hε hε0 hh ha,
        velocity_im_eq hf₀ hj hf hε hε0 hh ha₀ ha]
  exact e ▸ hh a ha

end FloerTheory.BorderedNice.Cell
