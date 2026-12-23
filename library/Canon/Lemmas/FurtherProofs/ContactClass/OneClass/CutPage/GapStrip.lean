/-
The strip along the edge of the disc with ends, from one end to the next.
-/
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Strip
import Canon.Lemmas.FurtherProofs.BorderedMoves.Strips
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The edge of a disc with ends, from one end to the next

Between two neighbouring ends each ray from the centre meets the edge `profile d = 0` inside the
circle once, and the radius of that point is a smooth function of the angle.  A strip along this
piece of the edge, which near its two ends is the rectangle across the end, makes the edge of the
disc a smooth boundary in coordinates.

## Main results

* `FarFloer.Contact.BandedDisc.exists_edgeRadius`: the radius of the edge on the rays.
* `FarFloer.Contact.BandedDisc.exists_gapStrip`: the strip along the edge, with given ends.
-/

open Set Function Filter Complex
open scoped Topology ContDiff Manifold Real

noncomputable section

namespace FarFloer.Contact.BandedDisc

variable {d : ℕ}

/-- The lobes on the unit circle. -/
theorem lobes_exp (hd : 0 < d) (x : ℝ) : lobes d (exp (x * I)) = Real.cos (2 * d * x) := by
  rw [lobes, if_neg hd.ne', sub_zero, ← exp_nat_mul, ← exp_ofReal_mul_I_re]
  push_cast
  ring_nf

/-- Inside the circle the profile has at most one zero on a ray. -/
theorem eq_of_profile_eq_zero {ζ : ℂ} {r s : ℝ} (hζ : ζ ≠ 0) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr5 : normSq (r • ζ) < 5) (hs5 : normSq (s • ζ) < 5) (hr0 : profile d (r • ζ) = 0)
    (hs0 : profile d (s • ζ) = 0) : r = s := by
  wlog h : r < s generalizing r s
  · rcases (not_lt.1 h).eq_or_lt with h' | h'
    exacts [h'.symm, (this hs hr hs5 hr5 hs0 hr0 h').symm]
  have h1 := rayProfile_lt (d := d) hζ hr h (by rw [← normSq_real_smul]; exact hs5.le)
  rw [rayProfile_of_neg (exists_deriv_profile_neg hr5 hr0).1.le, hr0,
    rayProfile_of_neg (exists_deriv_profile_neg hs5 hs0).1.le, hs0] at h1
  exact absurd h1 (lt_irrefl _)

/-- Where the lobes are negative the ray meets the edge inside the circle. -/
theorem exists_profile_eq_zero (hd : 0 < d) {x : ℝ} (hx : Real.cos (2 * d * x) < 0) :
    ∃ r : ℝ, 0 < r ∧ normSq (r • exp (x * I)) < 5 ∧ profile d (r • exp (x * I)) = 0 := by
  have hn : ∀ r : ℝ, normSq (r • exp (x * I)) = r ^ 2 := fun r => by
    rw [normSq_real_smul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, mul_one]
  have hl : ∀ r : ℝ, lobes d (r • exp (x * I)) ≤ 0 := fun r => by
    rw [lobes_real_smul, lobes_exp hd]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le
  have h5 : profile d (√5 • exp (x * I)) < 0 := by
    have h5' : normSq (√5 • exp (x * I)) = 5 := by rw [hn, Real.sq_sqrt (by norm_num)]
    rw [profile, h5', sub_self, zero_pow two_ne_zero, zero_div, add_zero, lobes_real_smul,
      lobes_exp hd]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hx)
      (pow_pos (denom_pos _) d)
  have h0 : 0 < profile d ((0 : ℝ) • exp (x * I)) := by
    rw [← rayProfile_of_neg (hl 0), zero_smul]
    exact rayProfile_zero_pos d
  have hcont : ContinuousOn (fun r : ℝ => profile d (r • exp (x * I))) (Icc 0 √5) :=
    ((contDiff_profile d).continuous.comp (continuous_id.smul continuous_const)).continuousOn
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo' (Real.sqrt_nonneg 5) hcont ⟨h5, h0⟩
  refine ⟨r, hr.1, ?_, he⟩
  rw [hn]
  exact (Real.lt_sqrt hr.1.le).1 hr.2

/-- **The edge along the rays**: where the lobes are negative the radius of the edge is a smooth
function of the angle. -/
theorem exists_edgeRadius (hd : 0 < d) : ∃ R : ℝ → ℝ, ∀ x : ℝ, Real.cos (2 * d * x) < 0 →
    0 < R x ∧ normSq (R x • exp (x * I)) < 5 ∧ profile d (R x • exp (x * I)) = 0 ∧
      ContDiffAt ℝ ∞ R x := by
  choose! R hR using fun x : ℝ => exists_profile_eq_zero (d := d) hd (x := x)
  refine ⟨R, fun x hx => ⟨(hR x hx).1, (hR x hx).2.1, (hR x hx).2.2, ?_⟩⟩
  have hp : ContDiff ℝ ∞ fun v : ℝ × ℝ => v.2 • exp (v.1 * I) :=
    contDiff_snd.smul (Complex.contDiff_exp.comp
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))
  have hF : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => profile d (v.2 • exp (v.1 * I))) (x, R x) :=
    ((contDiff_profile d).comp hp).contDiffAt
  have hinv : (fderiv ℝ (fun v : ℝ × ℝ => profile d (v.2 • exp (v.1 * I))) (x, R x) ∘L
      .inr ℝ ℝ ℝ).IsInvertible := by
    set L := fderiv ℝ (fun v : ℝ × ℝ => profile d (v.2 • exp (v.1 * I))) (x, R x) ∘L .inr ℝ ℝ ℝ
    have h1 : HasDerivAt (fun r : ℝ => profile d (r • exp (x * I))) (L 1) (R x) :=
      (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (R x)
        ((hasDerivAt_const (R x) x).prodMk (hasDerivAt_id (R x)))
    have h2 : HasDerivAt (fun r : ℝ => profile d (r • exp (x * I)))
        (fderiv ℝ (profile d) (R x • exp (x * I)) (exp (x * I))) (R x) :=
      ((contDiff_profile d).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (R x)
        (by simpa using (hasDerivAt_id (R x)).smul_const (exp (x * I)))
    have h3 := (exists_deriv_profile_neg (hR x hx).2.1 (hR x hx).2.2).2
    rw [map_smul, ← h1.unique h2, smul_eq_mul] at h3
    have h4 : L 1 ≠ 0 := right_ne_zero_of_mul h3.ne
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (L 1)⁻¹ • .id ℝ ℝ) ?_ ?_
    · ext
      simp [h4]
    · ext
      simp [h4]
  have hs := hF.contDiffAt_implicitFunction (by simp) hinv
  have h0 := hF.implicitFunction_apply_self (by simp) hinv
  have he := hF.eventually_apply_implicitFunction (by simp) hinv
  set g := hF.implicitFunction (by simp) hinv
  refine hs.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun y : ℝ => g y • exp (y * I)) x :=
    hs.continuousAt.smul (by fun_prop)
  have h0' : 0 < g x := by
    rw [h0]
    exact (hR x hx).1
  have h5 : normSq (g x • exp (x * I)) < 5 := by
    rw [h0]
    exact (hR x hx).2.1
  filter_upwards [he, hs.continuousAt.eventually (eventually_gt_nhds h0'),
    (continuous_normSq.continuousAt.comp hc).eventually (eventually_lt_nhds h5),
    (show ContinuousAt (fun y : ℝ => Real.cos (2 * d * y)) x by fun_prop).eventually
      (eventually_lt_nhds hx)] with y h1 h2 h3 h4
  exact eq_of_profile_eq_zero (exp_ne_zero _) (hR y h4).1.le h2.le (hR y h4).2.1 h3 (hR y h4).2.2
    (h1.trans (hR x hx).2.2)

/-- The rectangle across an end in affine coordinates of the plane is smooth and preserves
orientation. -/
theorem det_end_pos (hd : 0 < d) (n : ℕ) {p₀ α β σ t : ℝ} (h : α * σ < 0)
    (ht : |β + σ * t| < 4) :
    (∀ᶠ w in 𝓝 (t : ℂ), ContDiffAt ℝ ∞
      (fun w : ℂ => endMap d n (stripCoord d (p₀ + α * w.im, β + σ * w.re))) w) ∧
    0 < (fderiv ℝ
      (fun w : ℂ => endMap d n (stripCoord d (p₀ + α * w.im, β + σ * w.re))) t).det := by
  have hA : ∀ w : ℂ, |β + σ * w.re| < 4 → ContDiffAt ℝ ∞
      (fun w : ℂ => stripCoord d (p₀ + α * w.im, β + σ * w.re)) w := fun w hw =>
    (contDiffAt_stripCoord d (p := (p₀ + α * w.im, β + σ * w.re)) hw).comp w
      (f := fun w : ℂ => (p₀ + α * w.im, β + σ * w.re))
      ((contDiffAt_const.add (contDiffAt_const.mul imCLM.contDiff.contDiffAt)).prodMk
        (contDiffAt_const.add (contDiffAt_const.mul reCLM.contDiff.contDiffAt)))
  have him : ∀ w : ℂ, |β + σ * w.re| < 4 →
      (stripCoord d (p₀ + α * w.im, β + σ * w.re)).im < 5 := fun w hw => by
    rw [stripCoord_im]
    linarith [(abs_lt.1 hw).2]
  refine ⟨?_, ?_⟩
  · filter_upwards [(show ContinuousAt (fun w : ℂ => |β + σ * w.re|) t by fun_prop).eventually
      (eventually_lt_nhds (show |β + σ * (t : ℂ).re| < 4 from ht))] with w hw
    exact (contDiffAt_endMap (him w hw)).comp w (g := endMap d n) (hA w hw)
  · have ht' : |(β + σ * t) / 4| < 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith
    have hq := ((contDiffAt_halfWidth d ht').differentiableAt (by simp)).hasDerivAt
    have h1 : HasFDerivAt (fun w : ℂ => (β + σ * w.re) / 4) ((σ / 4) • reCLM) (t : ℂ) :=
      (((reCLM.hasFDerivAt.const_mul σ).const_add β).mul_const (4⁻¹ : ℝ)).congr_fderiv
        (by ext; simp; ring)
    have h2 : HasFDerivAt (fun w : ℂ => 2 * (p₀ + α * w.im) - 1) ((2 * α) • imCLM) (t : ℂ) :=
      ((((imCLM.hasFDerivAt.const_mul α).const_add p₀).const_mul 2).sub_const 1).congr_fderiv
        (by ext; simp; ring)
    have h3 := h2.mul (HasDerivAt.comp_hasFDerivAt (t : ℂ) (h₂ := halfWidth d) hq h1)
    have h4 : HasFDerivAt (fun w : ℂ => stripCoord d (p₀ + α * w.im, β + σ * w.re)) _ (t : ℂ) :=
      equivRealProdCLM.symm.hasFDerivAt.comp (t : ℂ) (h3.prodMk h1)
    have h5 := (hasFDerivAt_endMap (d := d) (j := n) (him t ht)).comp (t : ℂ) h4
    rw [show fderiv ℝ (fun w : ℂ => endMap d n (stripCoord d (p₀ + α * w.im, β + σ * w.re))) t = _
      from h5.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    refine mul_pos (det_endMap_deriv_pos d n (him t ht)) ?_
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
    nlinarith [mul_neg_of_pos_of_neg (halfWidth_pos hd ((β + σ * t) / 4)) h]

/-- The half width is smooth with positive derivative at positive heights. -/
theorem deriv_halfWidth_pos (hd : 0 < d) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    0 < deriv (halfWidth d) u := by
  have hx : -1 < -(u ^ 2 / 2) := neg_one_lt_neg_sq (by rwa [abs_of_pos h0])
  have hx' : -(u ^ 2 / 2) < 1 := by nlinarith
  have h2 : HasDerivAt (halfWidth d) _ u := ((Real.hasDerivAt_arccos hx.ne' hx'.ne).comp u
    (((hasDerivAt_pow 2 u).div_const 2).neg)).div_const (2 * d : ℝ)
  rw [h2.deriv]
  have h3 : 0 < √(1 - (-(u ^ 2 / 2)) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  refine div_pos ?_ (by positivity)
  rw [neg_mul_neg]
  refine mul_pos (one_div_pos.2 h3) ?_
  simpa using h0

/-- The edge of an end in polar coordinates. -/
theorem endMap_eq_smul (n : ℕ) (z : ℂ) : endMap d n z =
    Real.exp (Real.log (5 - z.im) / 2) • exp ((π * n / d + z.re : ℝ) * I) := by
  rw [endMap, exp_add, real_smul, ofReal_exp]

/-- On the edge of an end the radius is that of the ray. -/
theorem endMap_eq_edgeRadius (hd : 0 < d) {n : ℕ} {z : ℂ} (hz : |z.re| = halfWidth d z.im)
    (h0 : 0 < z.im) (h1 : z.im < 1) {x r : ℝ} (hx : exp (x * I) = exp ((π * n / d + z.re : ℝ) * I))
    (hr : 0 < r) (hr5 : normSq (r • exp (x * I)) < 5) (hr0 : profile d (r • exp (x * I)) = 0) :
    endMap d n z = r • exp (x * I) := by
  have him : |z.im| < 1 := by rwa [abs_of_pos h0]
  have h2 := endMap_eq_smul (d := d) n z
  rw [← hx] at h2
  have h3 : profile d (endMap d n z) = 0 := by
    rw [profile_endMap hd h1.le]
    exact (bandProfile_eq_zero_iff hd (hz ▸ (halfWidth_lt hd him).le) him).2 hz
  have h4 : normSq (endMap d n z) < 5 := by
    rw [normSq_endMap (by linarith)]
    linarith
  rw [h2] at h3 h4 ⊢
  rw [eq_of_profile_eq_zero (exp_ne_zero _) (Real.exp_pos _).le hr.le h4 hr5 h3 hr0]

/-- Between two ends the lobes are negative. -/
theorem cos_neg_of_mem_gap (hd : 0 < d) (j : ℕ) {x : ℝ}
    (h0 : π * j / d + halfWidth d (3 / 16) ≤ x) (h1 : x ≤ π * (j + 1) / d - halfWidth d (3 / 16)) :
    Real.cos (2 * d * x) < 0 := by
  have hd' : (0 : ℝ) < 2 * d := by positivity
  have hw : π / 2 < 2 * d * halfWidth d (3 / 16) := by
    rw [halfWidth, mul_div_cancel₀ _ hd'.ne']
    exact lt_of_not_ge fun h => by linarith [Real.arccos_le_pi_div_two.1 h]
  have e0 := mul_le_mul_of_nonneg_left h0 hd'.le
  have e1 := mul_le_mul_of_nonneg_left h1 hd'.le
  rw [mul_add, show 2 * d * (π * j / d) = j * (2 * π) by field_simp] at e0
  rw [mul_sub, show 2 * d * (π * (j + 1) / d) = j * (2 * π) + 2 * π by field_simp] at e1
  rw [← Real.cos_sub_nat_mul_two_pi _ j]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

/-- The angle along the edge from one end to the next, with the given germs in the ends. -/
theorem exists_gapAngle (hd : 0 < d) (j : ℕ) {m c m' c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : m + c < m' - c') :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      θ (m + 3 / 4 * c) = π * j / d + halfWidth d (3 / 16) ∧
      θ (m' - 3 / 4 * c') = π * (j + 1) / d - halfWidth d (3 / 16) ∧
      θ =ᶠ[𝓝 (m + 3 / 4 * c)] (fun t => π * j / d + halfWidth d ((t - m) / c / 4)) ∧
      θ =ᶠ[𝓝 (m' - 3 / 4 * c')] fun t => π * (j + 1) / d - halfWidth d ((m' - t) / c' / 4) := by
  have hw := halfWidth_lt (t := 3 / 16) hd (by rw [abs_of_pos] <;> norm_num)
  have key : ∀ {f : ℝ → ℝ} {s f' : ℝ}, ContDiff ℝ ∞ f → f s = 3 / 16 → HasDerivAt f f' s →
      (∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ (fun t => halfWidth d (f t)) t) ∧
        ∃ w > 0, HasDerivAt (fun t => halfWidth d (f t)) (w * f') s := by
    intro f s f' hf hs hf'
    have h1 : |f s| < 1 := by rw [hs, abs_of_pos] <;> norm_num
    refine ⟨?_, deriv (halfWidth d) (f s), deriv_halfWidth_pos hd (by rw [hs]; norm_num)
      (by rw [hs]; norm_num), ?_⟩
    · filter_upwards [hf.continuous.abs.continuousAt.eventually (eventually_lt_nhds h1)] with t ht
      exact (contDiffAt_halfWidth d ht).comp t hf.contDiffAt
    · exact ((contDiffAt_halfWidth d h1).differentiableAt (by simp)).hasDerivAt.comp s hf'
  have e₀ : (m + 3 / 4 * c - m) / c / 4 = 3 / 16 := by field_simp; ring
  have e₁ : (m' - (m' - 3 / 4 * c')) / c' / 4 = 3 / 16 := by field_simp; ring
  obtain ⟨s₀, w₀, hw₀, d₀⟩ := key (f := fun t => (t - m) / c / 4) (by fun_prop) e₀
    ((((hasDerivAt_id _).sub_const m).div_const c).div_const 4)
  obtain ⟨s₁, w₁, hw₁, d₁⟩ := key (f := fun t => (m' - t) / c' / 4) (by fun_prop) e₁
    ((((hasDerivAt_id _).const_sub m').div_const c').div_const 4)
  obtain ⟨θ, hθ, hθ', h₀, h₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (t₀ := m + 3 / 4 * c) (t₁ := m' - 3 / 4 * c') (by linarith)
    (ψ₀ := fun t => π * j / d + halfWidth d ((t - m) / c / 4))
    (ψ₁ := fun t => π * (j + 1) / d - halfWidth d ((m' - t) / c' / 4))
    (s₀.mono fun t ht => contDiffAt_const.add ht) (s₁.mono fun t ht => contDiffAt_const.sub ht)
    (by
      rw [e₀, e₁]
      have : π * (j + 1) / d = π * j / d + 2 * (π / (2 * d)) := by field_simp
      linarith)
    (by
      rw [(d₀.const_add _).deriv]
      positivity)
    (by
      rw [(d₁.const_sub _).deriv, neg_div, neg_div, mul_neg, neg_neg]
      positivity)
  exact ⟨θ, hθ, hθ', h₀.self_of_nhds.trans (by simp only [e₀]),
    h₁.self_of_nhds.trans (by simp only [e₁]), h₀, h₁⟩

/-- **The strip along the edge from one end to the next**, which near its ends is given by the
rectangles that cross these ends. -/
theorem exists_gapStrip {d : ℕ} (hd : 0 < d) {j j' : ℕ} (hj : j' = (j + 1) % (2 * d))
    {m c k m' c' k' : ℝ} (hc : 0 < c) (hk : 0 < k) (hc' : 0 < c') (hk' : 0 < k')
    (h : m + c < m' - c') :
    ∃ (S : ℂ → ℂ) (θ : ℝ → ℝ), Continuous θ ∧ StrictMono θ ∧
      θ (m + 3 / 4 * c) = π * j / d + halfWidth d (3 / 16) ∧
      θ (m' - 3 / 4 * c') = π * (j + 1) / d - halfWidth d (3 / 16) ∧
      (∀ t ∈ Icc (m + 3 / 4 * c) (m' - 3 / 4 * c'),
        (∀ᶠ w in 𝓝 (t : ℂ), ContDiffAt ℝ ∞ S w) ∧ 0 < (fderiv ℝ S t).det ∧
        normSq (S t) < 5 ∧ profile d (S t) = 0 ∧ S t = ‖S t‖ * exp (θ t * I)) ∧
      (∀ᶠ w in 𝓝 ((m + 3 / 4 * c : ℝ) : ℂ),
        S w = endMap d j (stripCoord d (1 - w.im / k, (w.re - m) / c))) ∧
      ∀ᶠ w in 𝓝 ((m' - 3 / 4 * c' : ℝ) : ℂ),
        S w = endMap d j' (stripCoord d (w.im / k', (m' - w.re) / c')) := by
  obtain ⟨R, hR⟩ := exists_edgeRadius hd
  obtain ⟨θ, hθ, hθ', ha, hb, hθ₀, hθ₁⟩ := exists_gapAngle hd j hc hc' h
  have hmono : StrictMono θ := strictMono_of_deriv_pos hθ'
  have hab : m + 3 / 4 * c < m' - 3 / 4 * c' := by linarith
  -- the lobes are negative along the angle
  have hcos : ∀ t ∈ Icc (m + 3 / 4 * c) (m' - 3 / 4 * c'), Real.cos (2 * d * θ t) < 0 :=
    fun t ht => cos_neg_of_mem_gap hd j (ha ▸ hmono.monotone ht.1) (hb ▸ hmono.monotone ht.2)
  have hcos' : ∀ t ∈ Icc (m + 3 / 4 * c) (m' - 3 / 4 * c'),
      ∀ᶠ s in 𝓝 t, Real.cos (2 * d * θ s) < 0 := fun t ht =>
    ((Real.continuous_cos.comp (continuous_const.mul hθ.continuous)).continuousAt).eventually
      (eventually_lt_nhds (hcos t ht))
  let γ : ℝ → ℂ := fun t => R (θ t) • exp (θ t * I)
  have hstrip : ∀ t ∈ Icc (m + 3 / 4 * c) (m' - 3 / 4 * c'),
      ∃ E, FurtherProofs.IsStripAt γ E t := fun t ht => by
    have hRθ : ∀ s, Real.cos (2 * d * θ s) < 0 → ContDiffAt ℝ ∞ (fun s => R (θ s)) s :=
      fun s hs => (hR _ hs).2.2.2.comp s hθ.contDiffAt
    have he : ContDiff ℝ ∞ fun s : ℝ => exp (θ s * I) :=
      Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp hθ).mul contDiff_const)
    refine FurtherProofs.exists_isStripAt ((hcos' t ht).mono fun s hs =>
      ((hRθ s hs).smul he.contDiffAt).contMDiffAt) fun h0 => ?_
    have h1 : HasDerivAt γ _ t :=
      ((hRθ t (hcos t ht)).differentiableAt (by simp)).hasDerivAt.smul
        (((hθ.differentiable (by simp) t).hasDerivAt.ofReal_comp.mul_const I).cexp)
    rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv] at h0
    have h2 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h0
    have h3 : exp (θ t * I) * ((deriv (fun s => R (θ s)) t : ℝ) +
        ((R (θ t) * deriv θ t : ℝ) : ℂ) * I) = 0 := by
      refine Eq.trans ?_ h2
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, real_smul]
      push_cast
      ring
    have h4 := congrArg im ((mul_eq_zero.1 h3).resolve_left (exp_ne_zero _))
    rw [add_im, ofReal_im, im_ofReal_mul, I_im, zero_add, mul_one, zero_im] at h4
    exact (mul_pos (hR _ (hcos t ht)).1 (hθ' t)).ne' h4
  -- near its ends the edge is given by the rectangles that cross them
  have hend : ∀ {n : ℕ} {p₀ α β σ s : ℝ}, α * σ < 0 → |2 * p₀ - 1| = 1 → β + σ * s = 3 / 4 →
      s ∈ Icc (m + 3 / 4 * c) (m' - 3 / 4 * c') →
      (∀ᶠ t in 𝓝 s, exp (θ t * I) =
        exp ((π * n / d + (2 * p₀ - 1) * halfWidth d ((β + σ * t) / 4) : ℝ) * I)) →
      FurtherProofs.IsStripAt γ
        (fun w => endMap d n (stripCoord d (p₀ + α * w.im, β + σ * w.re))) s := by
    intro n p₀ α β σ s hασ hp hs hs' he
    obtain ⟨h1, h2⟩ := det_end_pos hd n (p₀ := p₀) hασ (by rw [hs, abs_of_pos] <;> norm_num)
    refine ⟨h1.mono fun w hw => hw.contMDiffAt, by rwa [mfderiv_eq_fderiv], ?_⟩
    have hc : ContinuousAt (fun t : ℝ => β + σ * t) s := by fun_prop
    filter_upwards [he, hcos' s hs',
      hc.eventually (eventually_gt_nhds (show 0 < β + σ * s by rw [hs]; norm_num)),
      hc.eventually (eventually_lt_nhds (show β + σ * s < 4 by rw [hs]; norm_num))]
      with t h3 h4 h5 h6
    have h7 : (stripCoord d (p₀ + α * (t : ℂ).im, β + σ * (t : ℂ).re)).re =
        (2 * p₀ - 1) * halfWidth d ((β + σ * t) / 4) := by
      simp [stripCoord]
    refine endMap_eq_edgeRadius hd ?_ (div_pos h5 four_pos) ((div_lt_one four_pos).2 h6) (h7 ▸ h3)
      (hR _ h4).1 (hR _ h4).2.1 (hR _ h4).2.2.1
    rw [h7, abs_mul, hp, one_mul, abs_of_pos (halfWidth_pos hd _)]
    rfl
  have : RiemannSurface ℂ := ⟨⟩
  have h₀ := hend (n := j) (p₀ := 1) (α := -1 / k) (β := -m / c) (σ := 1 / c)
    (s := m + 3 / 4 * c) (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hk)
      (one_div_pos.2 hc)) (by norm_num) (by field_simp; ring) (left_mem_Icc.2 hab.le) (by
      filter_upwards [hθ₀] with t ht
      rw [ht, show (-m / c + 1 / c * t) / 4 = (t - m) / c / 4 by ring]
      norm_num)
  obtain ⟨q, hq⟩ : ∃ q, 2 * d * q + j' = j + 1 := ⟨_, hj ▸ Nat.div_add_mod (j + 1) (2 * d)⟩
  have h₁ := hend (n := j') (p₀ := 0) (α := 1 / k') (β := m' / c') (σ := -1 / c')
    (s := m' - 3 / 4 * c') (mul_neg_of_pos_of_neg (one_div_pos.2 hk')
      (div_neg_of_neg_of_pos (by norm_num) hc')) (by norm_num) (by field_simp; ring)
      (right_mem_Icc.2 hab.le) (by
      filter_upwards [hθ₁] with t ht
      rw [ht, show (m' / c' + -1 / c' * t) / 4 = (m' - t) / c' / 4 by ring,
        exp_eq_exp_iff_exists_int]
      refine ⟨q, ?_⟩
      have h2 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
      have h3 : (j + 1 : ℂ) = 2 * d * q + j' := by exact_mod_cast hq.symm
      push_cast
      rw [h3]
      field_simp
      ring)
  obtain ⟨S, hS, hS₀, hS₁⟩ := FurtherProofs.exists_strip hab hstrip h₀ h₁
  refine ⟨S, θ, hθ.continuous, hmono, ha, hb, fun t ht => ?_,
    hS₀.mono fun w hw => hw.trans ?_, hS₁.mono fun w hw => hw.trans ?_⟩
  rotate_left
  · simp only [show 1 + -1 / k * w.im = 1 - w.im / k by ring,
      show -m / c + 1 / c * w.re = (w.re - m) / c by ring]
  · simp only [show 0 + 1 / k' * w.im = w.im / k' by ring,
      show m' / c' + -1 / c' * w.re = (m' - w.re) / c' by ring]
  have hn := hR (θ t) (hcos t ht)
  have hSt : S t = R (θ t) • exp (θ t * I) := (hS t ht).eq.self_of_nhds
  refine ⟨(hS t ht).smooth.mono fun w hw => contMDiffAt_iff_contDiffAt.1 hw, ?_, ?_, ?_, ?_⟩
  · rw [← mfderiv_eq_fderiv]
    exact (hS t ht).det_pos
  · rw [hSt]
    exact hn.2.1
  · rw [hSt]
    exact hn.2.2.1
  · rw [hSt, norm_smul, norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hn.1.le, real_smul]

end FarFloer.Contact.BandedDisc
