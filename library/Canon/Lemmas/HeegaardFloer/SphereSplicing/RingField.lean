/-
Fields of invertible complex matrices on a ring.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.SimpleZero
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Representatives

/-!
# Fields of invertible complex matrices on a ring

A smooth field of invertible complex matrices on a ring about `0` winds some number `k` of times.
Near the outer border it is a field on the whole disc times `diag (z ^ k, 1, …, 1)`.

## Main results

* `HeegaardFloer.SphereSplicing.exists_ringExtension`: the extension to the disc.
* `HeegaardFloer.SphereSplicing.exists_eq_mul_firstScale`: the same about a point of the strip.
-/

open Set Filter FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Topology Real

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ}

/-! ### Turning a ring into a circle -/

/-- The angle `t` between `-2` and `2` spread over the circle. -/
def spread (t : ℝ) : ℝ := 2 * π * Real.smoothTransition ((t + 2) / 4) - π

theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 4))).sub contDiff_const

theorem spread_of_le {t : ℝ} (ht : t ≤ -2) : spread t = -π := by
  rw [spread, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem spread_of_ge {t : ℝ} (ht : 2 ≤ t) : spread t = π := by
  rw [spread, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The angle by which the direction of `z` is turned back. -/
def slack (z : ℂ) : ℝ := z.arg - spread z.arg

/-- Near the negative axis. -/
theorem arg_neg_cases {z : ℂ} (hz : -z ∈ Complex.slitPlane) (h : |(-z).arg| < 1) :
    2 ≤ |z.arg| ∧ slack z = (-z).arg := by
  have hπ := Real.pi_gt_three
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have h' := abs_lt.1 h
  by_cases h0 : 0 < z.im ∨ z.im = 0 ∧ z.re < 0
  · have e := Complex.arg_neg_eq_arg_sub_pi_iff.2 h0
    have h2 : 2 ≤ z.arg := by linarith
    exact ⟨h2.trans (le_abs_self _), by rw [slack, spread_of_ge h2, e]⟩
  · have h1 : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re := by
      rcases lt_trichotomy z.im 0 with h3 | h3 | h3
      · exact .inl h3
      · rcases lt_trichotomy z.re 0 with h4 | h4 | h4
        · exact absurd (.inr ⟨h3, h4⟩) h0
        · exact absurd (Complex.ext h4 h3) hz0
        · exact .inr ⟨h3, h4⟩
      · exact absurd (.inl h3) h0
    have e := Complex.arg_neg_eq_arg_add_pi_iff.2 h1
    have h2 : z.arg ≤ -2 := by linarith
    exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith, by rw [slack, spread_of_le h2, e]; ring⟩

/-- Near a point of the negative axis. -/
theorem eventually_arg_neg {z : ℂ} (h0 : z ≠ 0) (hz : z ∉ Complex.slitPlane) :
    -z ∈ Complex.slitPlane ∧ ∀ᶠ w in 𝓝 z, 2 ≤ |w.arg| ∧ slack w = (-w).arg := by
  obtain ⟨hre, him⟩ : z.re ≤ 0 ∧ z.im = 0 := by
    simpa [Complex.mem_slitPlane_iff] using hz
  have hre' : z.re < 0 := lt_of_le_of_ne hre fun h => h0 (Complex.ext h him)
  have hn : -z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl (by simpa using hre'))
  have ha : (-z).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simpa using hre, by simpa using him⟩
  have hc : ContinuousAt (fun w : ℂ => |(-w).arg|) z :=
    ((Complex.continuousAt_arg hn).comp (f := fun w : ℂ => -w) continuousAt_neg).abs
  refine ⟨hn, ?_⟩
  filter_upwards [(continuousAt_neg (x := z)).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds hn), hc.eventually_lt continuousAt_const
      (show |(-z).arg| < 1 by rw [ha]; norm_num)] with w hw hw'
  exact arg_neg_cases hw hw'

/-- The angle is smooth off the negative axis. -/
theorem contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have h : ContDiffAt ℝ ∞ (fun w => (Complex.log w).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
  simpa only [Complex.log_im] using h

theorem contDiffAt_slack {z : ℂ} (h0 : z ≠ 0) : ContDiffAt ℝ ∞ slack z := by
  by_cases hz : z ∈ Complex.slitPlane
  · exact (contDiffAt_arg hz).sub (contDiff_spread.contDiffAt.comp z (contDiffAt_arg hz))
  · obtain ⟨hn, he⟩ := eventually_arg_neg h0 hz
    exact ((contDiffAt_arg hn).comp z contDiff_neg.contDiffAt).congr_of_eventuallyEq
      (he.mono fun w hw => hw.2)

/-- The share of the radius that is kept. -/
def share (a b : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((‖z‖ - a) / (b - a))

/-- The punctured disc, squeezed onto the circle of radius `a` up to this radius, and kept from the
radius `b` on. -/
def squeeze (a b : ℝ) (z : ℂ) : ℂ :=
  ((a + share a b z * (‖z‖ - a)) / ‖z‖ : ℝ) * z *
    Complex.exp ((-((1 - share a b z) * slack z) : ℝ) * Complex.I)

variable {a b : ℝ} {z : ℂ}

theorem contDiffAt_norm_sub_div (h0 : z ≠ 0) (c e : ℝ) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ - c) / e) z :=
  ((contDiffAt_norm ℝ h0).sub contDiffAt_const).div_const e

theorem contDiffAt_share (h0 : z ≠ 0) : ContDiffAt ℝ ∞ (share a b) z :=
  Real.smoothTransition.contDiffAt.comp z (contDiffAt_norm_sub_div h0 a (b - a))

theorem contDiffAt_squeeze (h0 : z ≠ 0) : ContDiffAt ℝ ∞ (squeeze a b) z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ h0
  have hr : ContDiffAt ℝ ∞ (fun w => (a + share a b w * (‖w‖ - a)) / ‖w‖) z :=
    (contDiffAt_const.add ((contDiffAt_share h0).mul (hn.sub contDiffAt_const))).div hn
      (norm_ne_zero_iff.2 h0)
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hr).mul contDiffAt_id).mul
    (((Complex.ofRealCLM.contDiff.contDiffAt.comp z (((contDiffAt_const.sub
      (contDiffAt_share h0)).mul (contDiffAt_slack h0)).neg)).mul contDiffAt_const).cexp)

theorem share_of_le (hab : a < b) (h : ‖z‖ ≤ a) : share a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem share_of_ge (hab : a < b) (h : b ≤ ‖z‖) : share a b z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem squeeze_of_ge (hab : a < b) (h0 : z ≠ 0) (h : b ≤ ‖z‖) : squeeze a b z = z := by
  have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  simp [squeeze, share_of_ge hab h, hz]

theorem squeeze_of_le (hab : a < b) (h0 : z ≠ 0) (h : ‖z‖ ≤ a) :
    squeeze a b z = a * Complex.exp (spread z.arg * Complex.I) := by
  have hz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have h1 : (‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I) = z := Complex.norm_mul_exp_arg_mul_I z
  have h2 : (spread z.arg : ℂ) * Complex.I =
      z.arg * Complex.I + (-((1 - (0 : ℝ)) * slack z) : ℝ) * Complex.I := by
    rw [slack]
    push_cast
    ring
  have h3 : ((a / ‖z‖ : ℝ) : ℂ) * z = a * Complex.exp (z.arg * Complex.I) := by
    rw [Complex.ofReal_div, div_mul_eq_mul_div, div_eq_iff hz, mul_assoc, mul_comm (Complex.exp _),
      h1]
  rw [h2, Complex.exp_add, squeeze, share_of_le hab h, zero_mul, add_zero, h3, mul_assoc]

theorem norm_squeeze (ha : 0 < a) (hab : a < b) (h0 : z ≠ 0) :
    a ≤ ‖squeeze a b z‖ ∧ (a ≤ ‖z‖ → ‖squeeze a b z‖ ≤ ‖z‖) ∧ (‖z‖ ≤ a → ‖squeeze a b z‖ = a) := by
  have hz : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hs0 : 0 ≤ share a b z := Real.smoothTransition.nonneg _
  have hs1 : share a b z ≤ 1 := Real.smoothTransition.le_one _
  have hle : 0 ≤ share a b z * (‖z‖ - a) := by
    rcases le_total ‖z‖ a with h | h
    · simp [share_of_le hab h]
    · exact mul_nonneg hs0 (by linarith)
  have hn : ‖squeeze a b z‖ = a + share a b z * (‖z‖ - a) := by
    rw [squeeze, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) hz.le), div_mul_cancel₀ _ hz.ne']
  rw [hn]
  exact ⟨by linarith, fun h => by nlinarith, fun h => by simp [share_of_le hab h]⟩

/-! ### The extension -/

variable [NeZero d]

/-- **A field of invertible complex matrices on a ring** is near the outer border a field on the
disc, up to a power of the coordinate in the first entry. -/
theorem exists_ringExtension {r₀ r₁ : ℝ} (h0 : 0 < r₀) (h1 : r₀ < r₁)
    {G : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G {z | r₀ < ‖z‖ ∧ ‖z‖ < r₁})
    (hu : ∀ z, r₀ < ‖z‖ → ‖z‖ < r₁ → IsUnit (G z) ∧ Commute (G z) (Gauge.mulI d)) :
    ∃ (k : ℤ) (W : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ∃ r ∈ Ioo r₀ r₁,
      (∀ z, ‖z‖ < r₁ → ContDiffAt ℝ ∞ W z ∧ IsUnit (W z) ∧ Commute (W z) (Gauge.mulI d)) ∧
      ∀ z, r < ‖z‖ → ‖z‖ < r₁ → G z = W z * firstScale d (z ^ k) := by
  set a : ℝ := (2 * r₀ + r₁) / 3 with ha
  set b : ℝ := (r₀ + 2 * r₁) / 3 with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hra : r₀ < a := by rw [ha]; linarith
  have hab : a < b := by rw [ha, hb]; linarith
  have hb1 : b < r₁ := by rw [hb]; linarith
  have hGa : ∀ z, r₀ < ‖z‖ → ‖z‖ < r₁ → ContDiffAt ℝ ∞ G z := fun z hz hz' =>
    hG.contDiffAt (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz, hz'⟩)
  -- the loop
  set w : ℝ → ℂ := fun t => a * Complex.exp (spread t * Complex.I) with hw
  have hwn : ∀ t, ‖w t‖ = a := fun t => by
    rw [hw]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact Real.norm_of_nonneg ha0.le
  have hwr : ∀ t, r₀ < ‖w t‖ ∧ ‖w t‖ < r₁ := fun t => by rw [hwn]; exact ⟨hra, hab.trans hb1⟩
  have hws : ContDiff ℝ ∞ w := contDiff_const.mul
    (((Complex.ofRealCLM.contDiff.comp contDiff_spread).mul contDiff_const).cexp)
  have hna : ‖(-a : ℂ)‖ = a := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hwT : ∀ t, 2 ≤ |t| → w t = -a := fun t ht => by
    rcases le_abs.1 ht with h | h
    · simp [hw, spread_of_ge h]
    · simp [hw, spread_of_le (show t ≤ -2 by linarith), Complex.exp_neg]
  obtain ⟨hau, hai⟩ := hu (-a) (by rw [hna]; exact hra) (by rw [hna]; exact hab.trans hb1)
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t + 2) / 4) with hχ
  obtain ⟨m, P, hP, hPu, hP0, hP1, hPo⟩ := exists_loop_homotopy
    (L := fun t => Ring.inverse (G (-a)) * G (w t)) (T := 2)
    (contDiff_const.clm_comp (contDiff_iff_contDiffAt.2 fun t =>
      (hGa _ (hwr t).1 (hwr t).2).comp t hws.contDiffAt))
    (fun t => hau.ringInverse.mul (hu _ (hwr t).1 (hwr t).2).1)
    (fun t => (commute_inverse hai hau).mul_left (hu _ (hwr t).1 (hwr t).2).2)
    (fun t ht => by rw [hwT t ht, Ring.inverse_mul_cancel _ hau])
    (χ := χ) (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 4))
    (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun t ht => Real.smoothTransition.one_of_one_le (by linarith))
  have ha' : (-a : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hna]; exact ha0.ne')
  -- the field without its winding
  set G' : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun z => G z * firstScale d ((z / -a) ^ (-m))
    with hG'
  have hG's : ∀ z, r₀ < ‖z‖ → ‖z‖ < r₁ →
      ContDiffAt ℝ ∞ G' z ∧ IsUnit (G' z) ∧ Commute (G' z) (Gauge.mulI d) := fun z hz hz' => by
    have hz0 : z / -a ≠ 0 := div_ne_zero (norm_ne_zero_iff.1 (by linarith)) ha'
    refine ⟨(hGa z hz hz').clm_comp ?_,
      (hu z hz hz').1.mul (isUnit_firstScale (zpow_ne_zero _ hz0)),
      (hu z hz hz').2.mul_left (commute_firstScale_mulI _)⟩
    have hp : AnalyticAt ℝ (fun y : ℂ => (y / -a) ^ (-m)) z :=
      (analyticAt_id.div analyticAt_const ha').zpow hz0
    exact contDiffAt_const.add ((firstEntry d).contDiff.contDiffAt.comp z
      (hp.contDiffAt.sub contDiffAt_const))
  have hP1' : ∀ t, G (-a) * P (1, t) = G' (w t) := fun t => by
    have he : w t / -a = Complex.exp (2 * π * Complex.I * χ t) := by
      rw [hw, div_eq_iff ha', show (2 * π * Complex.I * χ t : ℂ) =
        spread t * Complex.I + π * Complex.I by
          simp only [spread, hχ]
          push_cast
          ring, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hP1, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hau, one_mul, endRotation_smul,
      endRotation_shiftEnd_zero]
    simp only [hG']
    rw [he, ← Complex.exp_int_mul]
    congr 3
    push_cast
    ring
  set ζ : ℂ → ℝ := fun z => Real.smoothTransition ((‖z‖ - a / 3) / (a / 3)) with hζ
  set W' : ℂ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun z =>
    if ‖z‖ < a then G (-a) * P (ζ z, z.arg) else G' (squeeze a b z) with hW'
  have hout : ∀ z, 2 * a / 3 < ‖z‖ → W' z = G' (squeeze a b z) := fun z hz => by
    simp only [hW']
    split_ifs with h
    · rw [squeeze_of_le hab (norm_ne_zero_iff.1 (by linarith)) h.le, hζ]
      beta_reduce
      rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), hP1']
    · rfl
  have hW's : ∀ z, ‖z‖ < r₁ →
      ContDiffAt ℝ ∞ W' z ∧ IsUnit (W' z) ∧ Commute (W' z) (Gauge.mulI d) := fun z hz => by
    rcases lt_or_ge (2 * a / 3) ‖z‖ with h | h
    · have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      obtain ⟨hs1, hs2, hs3⟩ := norm_squeeze (b := b) ha0 hab hz0
      obtain ⟨hg1, hg2, hg3⟩ := hG's (squeeze a b z) (by linarith)
        ((le_total a ‖z‖).elim (fun h => (hs2 h).trans_lt hz) fun h => by rw [hs3 h]; linarith)
      rw [hout z h]
      exact ⟨(hg1.comp z (contDiffAt_squeeze hz0)).congr_of_eventuallyEq
        ((continuous_norm.continuousAt.eventually_const_lt h).mono hout), hg2, hg3⟩
    · have hza : ‖z‖ < a := by linarith
      have hev : W' =ᶠ[𝓝 z] fun z => G (-a) * P (ζ z, z.arg) :=
        (continuous_norm.continuousAt.eventually_lt_const hza).mono fun y hy => if_pos hy
      refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ hev, ?_⟩
      · by_cases h0 : z = 0
        · refine (contDiffAt_const (c := G (-a))).congr_of_eventuallyEq ?_
          filter_upwards [continuous_norm.continuousAt.eventually_lt_const
            (show ‖z‖ < a / 3 by rw [h0, norm_zero]; linarith)] with y hy
          rw [hζ]
          beta_reduce
          rw [Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), hP0, mul_one]
        · by_cases hs : z ∈ Complex.slitPlane
          · exact contDiffAt_const.clm_comp (hP.contDiffAt.comp z
              ((Real.smoothTransition.contDiffAt.comp z (contDiffAt_norm_sub_div h0 _ _)).prodMk
                (contDiffAt_arg hs)))
          · refine (contDiffAt_const (c := G (-a))).congr_of_eventuallyEq ?_
            exact (eventually_arg_neg h0 hs).2.mono fun y hy => by
              simp only [hPo _ _ hy.1, mul_one]
      · simp only [hW', if_pos hza]
        exact ⟨hau.mul (hPu _).1, hai.mul_left (hPu _).2⟩
  refine ⟨m, fun z => W' z * firstScale d ((-a : ℂ) ^ (-m)), b, ⟨hra.trans hab, hb1⟩,
    fun z hz => ⟨(hW's z hz).1.clm_comp contDiffAt_const,
      (hW's z hz).2.1.mul (isUnit_firstScale (zpow_ne_zero _ ha')),
      (hW's z hz).2.2.mul_left (commute_firstScale_mulI _)⟩, fun z hz hz' => ?_⟩
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  simp only [hout z (by linarith), squeeze_of_ge hab hz0 hz.le, hG']
  rw [mul_assoc, mul_assoc, firstScale_mul, firstScale_mul,
    show (z / -a) ^ (-m) * ((-a : ℂ) ^ (-m) * z ^ m) = 1 by
      rw [← mul_assoc, ← mul_zpow, div_mul_cancel₀ _ ha', zpow_neg, inv_mul_cancel₀
        (zpow_ne_zero _ hz0)], firstScale_one, mul_one]

/-! ### Rings in the strip -/

/-- The distance from `c` is the size of the coordinate centred there. -/
theorem distFrom_eq_norm (c q : ℝ × ℝ) :
    StripRep.distFrom c q = ‖planeCoord c q‖ := by
  refine congrArg norm (Complex.ext ?_ ?_) <;> simp [planeCoord]

/-- The extension about a point `c` of the strip. -/
theorem exists_eq_mul_firstScale {c : ℝ × ℝ} {r₀ r₁ : ℝ} (h0 : 0 < r₀) (h1 : r₀ < r₁)
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G {q | r₀ < StripRep.distFrom c q ∧ StripRep.distFrom c q < r₁})
    (hu : ∀ q, r₀ < StripRep.distFrom c q → StripRep.distFrom c q < r₁ →
      IsUnit (G q) ∧ Commute (G q) (Gauge.mulI d)) :
    ∃ (k : ℤ) (W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ∃ r ∈ Ioo r₀ r₁,
      ContDiffOn ℝ ∞ W {q | StripRep.distFrom c q < r₁} ∧
      (∀ q, StripRep.distFrom c q < r₁ → IsUnit (W q) ∧ Commute (W q) (Gauge.mulI d)) ∧
      ∀ q, r < StripRep.distFrom c q → StripRep.distFrom c q < r₁ →
        G q = W q * firstScale d (planeCoord c q ^ k) := by
  simp only [distFrom_eq_norm] at *
  set e : ℂ → ℝ × ℝ := fun z => (c.1 + z.re, c.2 + z.im) with he
  have he1 : ∀ z, planeCoord c (e z) = z := fun z => by
    apply Complex.ext <;> simp [planeCoord, he]
  have he2 : ∀ q, e (planeCoord c q) = q := fun q => by
    ext <;> simp [planeCoord, he]
  have hes : ContDiff ℝ ∞ e := (contDiff_const.add Complex.reCLM.contDiff).prodMk
    (contDiff_const.add Complex.imCLM.contDiff)
  obtain ⟨k, W, r, hr, hW, hGW⟩ := exists_ringExtension h0 h1 (G := fun z => G (e z))
    (hG.comp hes.contDiffOn fun z hz => by
      show _ ∧ _
      rw [he1]
      exact hz)
    (fun z hz hz' => hu (e z) (by rwa [he1]) (by rwa [he1]))
  refine ⟨k, fun q => W (planeCoord c q), r, hr, fun q hq =>
    ((hW _ hq).1.comp q (contDiff_planeCoord c).contDiffAt).contDiffWithinAt,
    fun q hq => (hW _ hq).2, fun q hq hq' => ?_⟩
  simpa only [he2] using hGW (planeCoord c q) hq hq'

end HeegaardFloer.SphereSplicing
