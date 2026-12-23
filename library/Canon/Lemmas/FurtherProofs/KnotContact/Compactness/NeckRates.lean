/-
Rates of decay of the derivatives of maps on longer and longer necks.
-/
import Canon.Lemmas.Analysis.SegmentInterpolation
import Canon.Lemmas.FloerAnalysis.REG.DecayDerivatives
import Canon.Lemmas.KnotContact.HalfPlane.StripBound

/-!
# Rates of decay on necks

Let `f n` be maps of the necks `t n < re w < t' n` of the strip, all of whose derivatives are
bounded for large `n`.  If the maps decay exponentially with the distance from the two ends of the
neck, then so do all their derivatives, at one half of the rate: Landau's inequality makes the rates
concave in the order.

## Main definitions

* `KnotContact.Compactness.neckDepth`: the distance from the ends of a neck.
* `KnotContact.Compactness.HasRate`: the rates of decay of the derivatives.

## Main results

* `KnotContact.Compactness.HasRate.half`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- How far the point `w` of the strip is from the ends of the neck `t < re w < t'`. -/
def neckDepth (t t' : ℝ) (w : ℂ) : ℝ :=
  min (w.re - t) (t' - w.re)

/-- The points of the strip between the ends of a neck. -/
def neck (t t' : ℝ) : Set ℂ :=
  endStrip ∩ {w | 0 < neckDepth t t' w}

/-- On the necks the derivatives of order `k` of the maps `f n` decay at the rate `r`, from the
depth `θ` on. -/
def HasRate (t t' : ℕ → ℝ) (θ : ℝ) (f : ℕ → ℂ → F) (k : ℕ) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ w ∈ endStrip, θ ≤ neckDepth (t n) (t' n) w →
    ‖iteratedFDerivWithin ℝ k (f n) endStrip w‖ ≤ C * Real.exp (-r * neckDepth (t n) (t' n) w)

theorem continuous_neckDepth (t t' : ℝ) : Continuous (neckDepth t t') :=
  (Complex.continuous_re.sub continuous_const).min (continuous_const.sub Complex.continuous_re)

theorem neckDepth_sub_le (t t' : ℝ) (w z : ℂ) :
    neckDepth t t' w - ‖z - w‖ ≤ neckDepth t t' z := by
  have h := abs_le.1 (Complex.abs_re_le_norm (z - w))
  rw [Complex.sub_re] at h
  have h1 : neckDepth t t' w ≤ w.re - t := min_le_left _ _
  have h2 : neckDepth t t' w ≤ t' - w.re := min_le_right _ _
  exact le_min (by linarith) (by linarith)

theorem norm_le_add_of_complex (L : ℂ →L[ℝ] F) : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  refine L.opNorm_le_bound (by positivity) fun z => ?_
  have : L z = z.re • L 1 + z.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [this, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (norm_nonneg _)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (norm_nonneg _)

theorem convex_neck (t t' : ℝ) : Convex ℝ (neck t t') := by
  have h : neck t t' = (endStrip ∩ {w | t < w.re}) ∩ {w | w.re < t'} := by
    ext w
    simp [neck, neckDepth, and_assoc]
  rw [h]
  exact ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le Real.pi)).inter
    (convex_halfSpace_re_gt t) |>.inter (convex_halfSpace_re_lt t')

/-- Landau's inequality along a segment. -/
theorem norm_fderivWithin_iteratedFDerivWithin_apply_le {f : ℂ → F} {S : Set ℂ} (hS : Convex ℝ S)
    (hu : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) {k : ℕ} {w v : ℂ} (hw : w ∈ S)
    (hv : w + v ∈ S) {A B : ℝ} (hA : ‖iteratedFDerivWithin ℝ k f S w‖ ≤ A)
    (hA' : ‖iteratedFDerivWithin ℝ k f S (w + v)‖ ≤ A)
    (hB : ∀ z ∈ segment ℝ w (w + v), ‖iteratedFDerivWithin ℝ (k + 2) f S z‖ ≤ B) :
    ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S w v‖ ≤ 2 * A + B * ‖v‖ ^ 2 := by
  have hd (m : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m f S) S :=
    hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast ENat.natCast_lt_top m) hu
  have hsub : segment ℝ w (w + v) ⊆ S := hS.segment_subset hw hv
  have key : ∀ z ∈ segment ℝ w (w + v), ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S z -
      fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S w‖ ≤ B * ‖v‖ := fun z hz => by
    have hI : fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S z -
        fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S w =
          continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℂ) F
            (iteratedFDerivWithin ℝ (k + 1) f S z - iteratedFDerivWithin ℝ (k + 1) f S w) := rfl
    rw [hI, LinearIsometryEquiv.norm_map]
    have h := (convex_segment w (w + v)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => ((hd (k + 1) y (hsub hy)).hasFDerivWithinAt).mono hsub)
      (fun y hy => norm_fderivWithin_iteratedFDerivWithin.trans_le (hB y hy))
      (left_mem_segment ℝ _ _) hz
    refine h.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hB z hz)))
    obtain ⟨c, hc, rfl⟩ := (segment_eq_image' ℝ w (w + v)).subset hz
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.1]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2
  have h := FloerAnalysis.norm_apply_le_of_lipschitz_fderivWithin hS (hd k) hw hv key
  rw [add_sub_cancel_left] at h
  nlinarith

/-- From a point of the neck one can go some way in both directions. -/
theorem exists_direction {t t' θ h : ℝ} (ht : t + 2 ≤ t') (h0 : 0 ≤ h) (hθ : 0 < θ)
    (hh : h + θ ≤ 1) {w : ℂ} (hw : w ∈ endStrip) (hd : θ ≤ neckDepth t t' w) {e : ℂ}
    (he : e = 1 ∨ e = Complex.I) :
    ∃ v : ℂ, (v = h • e ∨ v = -(h • e)) ∧ ∀ z ∈ segment ℝ w (w + v),
      z ∈ endStrip ∧ θ ≤ neckDepth t t' z := by
  have hπ := Real.two_le_pi
  have h1 : θ ≤ w.re - t := hd.trans (min_le_left _ _)
  have h2 : θ ≤ t' - w.re := hd.trans (min_le_right _ _)
  have h3 := hw.1
  have h4 := hw.2
  have key (v : ℂ) : ∀ z ∈ segment ℝ w (w + v), ∃ c ∈ Icc (0 : ℝ) 1, z.re = w.re + c * v.re ∧
      z.im = w.im + c * v.im := fun z hz => by
    obtain ⟨c, hc, rfl⟩ := (segment_eq_image' ℝ w (w + v)).subset hz
    exact ⟨c, hc, by simp, by simp⟩
  rcases he with rfl | rfl
  · rcases le_total (w.re - t) (t' - w.re) with h5 | h5
    · refine ⟨_, Or.inl rfl, fun z hz => ?_⟩
      obtain ⟨c, hc, h6, h7⟩ := key _ z hz
      simp only [Complex.real_smul, mul_one, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        add_zero] at h6 h7
      have := mul_nonneg hc.1 h0
      have := mul_le_of_le_one_left h0 hc.2
      exact ⟨by rwa [endStrip, mem_ofPred_eq, h7], le_min (by linarith) (by linarith)⟩
    · refine ⟨_, Or.inr rfl, fun z hz => ?_⟩
      obtain ⟨c, hc, h6, h7⟩ := key _ z hz
      simp only [Complex.real_smul, mul_one, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, mul_zero, add_zero] at h6 h7
      have := mul_nonneg hc.1 h0
      have := mul_le_of_le_one_left h0 hc.2
      exact ⟨by rwa [endStrip, mem_ofPred_eq, h7], le_min (by linarith) (by linarith)⟩
  · rcases le_total w.im (Real.pi / 2) with h5 | h5
    · refine ⟨_, Or.inl rfl, fun z hz => ?_⟩
      obtain ⟨c, hc, h6, h7⟩ := key _ z hz
      simp at h6 h7
      have := mul_nonneg hc.1 h0
      have := mul_le_of_le_one_left h0 hc.2
      exact ⟨⟨by linarith, by linarith⟩, le_min (by linarith) (by linarith)⟩
    · refine ⟨_, Or.inr rfl, fun z hz => ?_⟩
      obtain ⟨c, hc, h6, h7⟩ := key _ z hz
      simp at h6 h7
      have := mul_nonneg hc.1 h0
      have := mul_le_of_le_one_left h0 hc.2
      exact ⟨⟨by linarith, by linarith⟩, le_min (by linarith) (by linarith)⟩

theorem HasRate.mono {t t' : ℕ → ℝ} {θ : ℝ} {f : ℕ → ℂ → F} (hθ : 0 < θ) {k : ℕ} {r s : ℝ}
    (hrs : s ≤ r) (h : HasRate t t' θ f k r) : HasRate t t' θ f k s := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, hC.mono fun n hC w hw hd => (hC w hw hd).trans ?_⟩
  exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (abs_nonneg C)

/-- The rate of an order is at least the mean of those of its neighbours. -/
theorem HasRate.step {t t' : ℕ → ℝ} {θ : ℝ} {f : ℕ → ℂ → F} (hθ : 0 < θ) (hθ' : θ < 1)
    (ht : ∀ n, t n + 2 ≤ t' n) (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (neck (t n) (t' n)))
    {k : ℕ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : HasRate t t' θ f k r)
    (h' : HasRate t t' θ f (k + 2) s) : HasRate t t' θ f (k + 1) (min r ((r + s) / 2)) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  set m := min r ((r + s) / 2)
  set ρ := 1 - θ
  have hρ : 0 < ρ := sub_pos.2 hθ'
  refine ⟨2 * (2 * |C| * Real.exp r / ρ + |C'| * Real.exp s), ?_⟩
  filter_upwards [hf, hC, hC'] with n hf hC hC' w hw hd
  set d := neckDepth (t n) (t' n) w
  set h := ρ * Real.exp (-(r - m) * d)
  have hm : 0 ≤ r - m := sub_nonneg.2 (min_le_left _ _)
  have hm' : m ≤ r - m + s := by
    have : m ≤ (r + s) / 2 := min_le_right _ _
    linarith
  have hd0 : 0 ≤ d := hθ.le.trans hd
  have hh : 0 < h := by positivity
  have hh' : h ≤ ρ := mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 (by nlinarith))
  have hU : IsOpen {z | 0 < neckDepth (t n) (t' n) z} :=
    isOpen_lt continuous_const (continuous_neckDepth _ _)
  have hS (j : ℕ) {z : ℂ} (hz : θ ≤ neckDepth (t n) (t' n) z) :
      iteratedFDerivWithin ℝ j (f n) endStrip z =
        iteratedFDerivWithin ℝ j (f n) (neck (t n) (t' n)) z :=
    (iteratedFDerivWithin_inter_open hU (hθ.trans_le hz)).symm
  have hu : UniqueDiffOn ℝ (neck (t n) (t' n)) := uniqueDiffOn_endStrip.inter hU
  have key (e : ℂ) (he : e = 1 ∨ e = Complex.I) :
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) (neck (t n) (t' n)))
        (neck (t n) (t' n)) w e‖ ≤
          (2 * |C| * Real.exp r / ρ + |C'| * Real.exp s) * Real.exp (-m * d) := by
    have he1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
    obtain ⟨v, hv, hz⟩ := exists_direction (ht n) hh.le hθ (by linarith) hw hd he
    have hvn : ‖v‖ = h := by
      rcases hv with rfl | rfl <;> simp [he1, abs_of_pos hh]
    have hdz {z : ℂ} (hz : z ∈ segment ℝ w (w + v)) : d - 1 ≤ neckDepth (t n) (t' n) z := by
      have h1 := neckDepth_sub_le (t n) (t' n) w z
      have h2 : ‖z - w‖ ≤ ‖v‖ := by
        obtain ⟨c, hc, rfl⟩ := (segment_eq_image' ℝ w (w + v)).subset hz
        rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.1]
        exact mul_le_of_le_one_left (norm_nonneg v) hc.2
      linarith
    have hexp {a b : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ segment ℝ w (w + v)) :
        b * Real.exp (-a * neckDepth (t n) (t' n) z) ≤ |b| * Real.exp a * Real.exp (-a * d) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul (le_abs_self b) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg b)
      nlinarith [hdz hz]
    have hl := norm_fderivWithin_iteratedFDerivWithin_apply_le (k := k) (convex_neck (t n) (t' n))
      hu hf ⟨hw, hθ.trans_le hd⟩ (v := v) ⟨(hz _ (right_mem_segment ℝ _ _)).1,
        hθ.trans_le (hz _ (right_mem_segment ℝ _ _)).2⟩ (A := |C| * Real.exp r * Real.exp (-r * d))
      (B := |C'| * Real.exp s * Real.exp (-s * d))
      (by
        rw [← hS _ hd]
        exact (hC w hw hd).trans (hexp hr (left_mem_segment ℝ _ _)))
      (by
        rw [← hS _ (hz _ (right_mem_segment ℝ _ _)).2]
        exact (hC _ (hz _ (right_mem_segment ℝ _ _)).1 (hz _ (right_mem_segment ℝ _ _)).2).trans
          (hexp hr (right_mem_segment ℝ _ _)))
      (fun z hz' => by
        rw [← hS _ (hz z hz').2]
        exact (hC' z (hz z hz').1 (hz z hz').2).trans (hexp hs hz'))
    rw [hvn] at hl
    have hve : ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n) (neck (t n) (t' n)))
        (neck (t n) (t' n)) w v‖ = h * ‖fderivWithin ℝ (iteratedFDerivWithin ℝ k (f n)
          (neck (t n) (t' n))) (neck (t n) (t' n)) w e‖ := by
      rcases hv with rfl | rfl
      · rw [map_smul, norm_smul, Real.norm_of_nonneg hh.le]
      · rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg hh.le]
    rw [hve] at hl
    have h1 : Real.exp (-r * d) = h / ρ * Real.exp (-m * d) := by
      rw [mul_div_cancel_left₀ _ hρ.ne', ← Real.exp_add]
      ring_nf
    have h2 : Real.exp (-s * d) * h ≤ Real.exp (-m * d) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le
        (sub_le_self 1 hθ.le)) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    refine le_of_mul_le_mul_left (hl.trans ?_) hh
    rw [h1, add_mul, mul_add]
    refine add_le_add (le_of_eq (by ring)) ?_
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg hh.le (mul_nonneg (abs_nonneg C') (Real.exp_pos s).le))
    linarith
  rw [hS _ hd, ← norm_fderivWithin_iteratedFDerivWithin]
  refine (norm_le_add_of_complex _).trans ?_
  linarith [key 1 (Or.inl rfl), key Complex.I (Or.inr rfl)]

/-- **Rates of derivatives.**  If all derivatives are bounded and the maps decay at the rate `r`,
then all derivatives decay at the rate `r / 2`. -/
theorem HasRate.half {t t' : ℕ → ℝ} {θ : ℝ} {f : ℕ → ℂ → F} (hθ : 0 < θ) (hθ' : θ < 1)
    (ht : ∀ n, t n + 2 ≤ t' n) (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (neck (t n) (t' n)))
    (hb : ∀ k, HasRate t t' θ f k 0) {r : ℝ} (hr : 0 < r) (h : HasRate t t' θ f 0 r) (k : ℕ) :
    HasRate t t' θ f k (r / 2) :=
  SegmentInterpolation.half_rate_all_orders hr (fun _ _ _ hle h => h.mono hθ hle) hb h
    (fun _ _ _ hr hs h h' => h.step hθ hθ' ht hf hr hs h') k

end KnotContact.Compactness
