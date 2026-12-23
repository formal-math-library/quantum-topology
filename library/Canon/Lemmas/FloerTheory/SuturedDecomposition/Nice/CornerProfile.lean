/-
The profile of a row of corners and the push of a collar down to it.
-/
import Canon.Lemmas.Surface.EndCollars
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Corners and the push down to them

The upper arcs `t = cornerTop (x - jπ)` of a row of ovals, one for each integer `j`, have as their
maximum the profile `cornerProfile 0 x`, with a corner between two neighbours.  The profiles
`cornerProfile s x` grow with `s` from it to zero at `s = 1` and are smooth for positive `s`, so
that, with the depth added, they give a diffeomorphism of a collar onto what lies above the
corners.

## Main definitions

* `FarFloer.Sutured.cornerTop`, `FarFloer.Sutured.cornerProfile`: the arcs and the profiles.
* `FarFloer.Sutured.Chain`: corners equally spaced on an interval of angles, with their `dip`.
* `FarFloer.Sutured.IsDip`, `FarFloer.Sutured.collarPush`: the push of a collar.

## Main results

* `FarFloer.Sutured.Chain.isDip`: a row of corners gives a dip.
* `FarFloer.Sutured.IsDip.det_collarPush_pos`, `FarFloer.Sutured.IsDip.image_collarPush`.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff

namespace FarFloer.Sutured

/-- The upper arc of an oval of the row, over `|x| < 2π/3`. -/
def cornerTop (x : ℝ) : ℝ := √(1 / 3 + 2 / 3 * cos x) - 1

/-- The profile of the row at the stage `s`. -/
def cornerProfile (s x : ℝ) : ℝ :=
  √(1 / 3 + 2 / 3 * √(cos x ^ 2 + s ^ 2 * sin x ^ 2)) - 1

theorem continuous_cornerProfile : Continuous fun w : ℝ × ℝ => cornerProfile w.1 w.2 := by
  unfold cornerProfile
  fun_prop

theorem contDiffAt_cornerProfile {w : ℝ × ℝ} (hs : w.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => cornerProfile w.1 w.2) w := by
  have hpos : 0 < cos w.2 ^ 2 + w.1 ^ 2 * sin w.2 ^ 2 := by
    by_contra! h
    have h1 : cos w.2 ^ 2 = 0 := by nlinarith [sq_nonneg (cos w.2), sq_nonneg (w.1 * sin w.2)]
    have h2 : w.1 ^ 2 * sin w.2 ^ 2 = 0 := by
      nlinarith [sq_nonneg (cos w.2), sq_nonneg (w.1 * sin w.2)]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hs (pow_eq_zero_iff (two_ne_zero) |>.1 h3)
    · linarith [sin_sq_add_cos_sq w.2]
  unfold cornerProfile
  refine ((contDiffAt_const.add (contDiffAt_const.mul ?_)).sqrt ?_).sub contDiffAt_const
  · exact (((contDiff_cos.comp contDiff_snd).pow 2).add ((contDiff_fst.pow 2).mul
      ((contDiff_sin.comp contDiff_snd).pow 2))).contDiffAt.sqrt hpos.ne'
  · positivity

theorem cornerProfile_periodic (s x : ℝ) (k : ℤ) :
    cornerProfile s (x + k * π) = cornerProfile s x := by
  have hc : cos (x + k * π) ^ 2 = cos x ^ 2 := by
    rcases k.even_or_odd with h | h
    · rw [cos_add_int_mul_pi, h.neg_one_zpow, one_mul]
    · rw [cos_add_int_mul_pi, h.neg_one_zpow, neg_one_mul, neg_sq]
  have hsn : sin (x + k * π) ^ 2 = sin x ^ 2 := by
    linarith [sin_sq_add_cos_sq (x + k * π), sin_sq_add_cos_sq x]
  rw [cornerProfile, cornerProfile, hc, hsn]

theorem cornerProfile_one (x : ℝ) : cornerProfile 1 x = 0 := by
  rw [cornerProfile, one_pow, one_mul, cos_sq_add_sin_sq, sqrt_one,
    show (1 / 3 + 2 / 3 * 1 : ℝ) = 1 by norm_num, sqrt_one, sub_self]

theorem cornerProfile_int_mul_pi (s : ℝ) (k : ℤ) : cornerProfile s (k * π) = 0 := by
  have h := cornerProfile_periodic s 0 k
  rw [zero_add] at h
  rw [h, cornerProfile, cos_zero, sin_zero]
  norm_num

theorem cornerProfile_mono {s s' : ℝ} (h0 : 0 ≤ s) (h : s ≤ s') (x : ℝ) :
    cornerProfile s x ≤ cornerProfile s' x := by
  unfold cornerProfile
  gcongr

theorem cornerProfile_nonpos {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (x : ℝ) :
    cornerProfile s x ≤ 0 :=
  (cornerProfile_mono h0 h1 x).trans_eq (cornerProfile_one x)

/-- No oval rises above the profile. -/
theorem cornerTop_le_cornerProfile (s x : ℝ) : cornerTop x ≤ cornerProfile s x := by
  have h : cos x ≤ √(cos x ^ 2 + s ^ 2 * sin x ^ 2) :=
    le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  unfold cornerTop cornerProfile
  gcongr

/-- The profile at stage zero follows each oval over half a period on either side of it. -/
theorem cornerProfile_zero {x : ℝ} (hx : |x| ≤ π / 2) : cornerProfile 0 x = cornerTop x := by
  rw [cornerProfile, cornerTop, zero_pow two_ne_zero, zero_mul, add_zero,
    sqrt_sq (cos_nonneg_of_mem_Icc (abs_le.1 hx))]

/-- A dip of the angle that depends on a stage: it vanishes at stage one and grows with it. -/
structure IsDip (G : ℝ → ℝ → ℝ) : Prop where
  /-- It is continuous. -/
  continuous : Continuous fun w : ℝ × ℝ => G w.1 w.2
  /-- It is smooth at positive stages. -/
  contDiffAt : ∀ w : ℝ × ℝ, 0 < w.1 → ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => G w.1 w.2) w
  /-- It is periodic in the angle. -/
  periodic : ∀ s, Periodic (G s) (2 * π)
  /-- It grows with the stage. -/
  mono : ∀ s s' θ, 0 ≤ s → s ≤ s' → G s θ ≤ G s' θ
  /-- It vanishes at stage one. -/
  apply_one : ∀ θ, G 1 θ = 0
  /-- It is above `-1`. -/
  neg_one_lt : ∀ θ, -1 < G 0 θ

/-- The function that is `f` on the turn that starts at `a` and has period a turn. -/
def turned {α : Type*} (a : ℝ) (f : ℝ → α) (θ : ℝ) : α := f (toIcoMod two_pi_pos a θ)

theorem turned_periodic {α : Type*} (a : ℝ) (f : ℝ → α) : Periodic (turned a f) (2 * π) :=
  fun θ => by rw [turned, turned, toIcoMod_add_right]

theorem turned_of_mem {α : Type*} {a θ : ℝ} (f : ℝ → α) (hθ : θ ∈ Ico a (a + 2 * π)) :
    turned a f θ = f θ := by
  rw [turned, (toIcoMod_eq_self two_pi_pos).2 hθ]

/-- Near every point a turned function is a translate, or zero, if it vanishes near the ends of
its turn. -/
theorem turned_eventuallyEq {E : Type*} [TopologicalSpace E] {a δ : ℝ} (hδ : 0 < δ)
    {f : E → ℝ → ℝ} (h0 : ∀ x θ, θ < a + δ ∨ a + 2 * π - δ < θ → f x θ = 0) (w : E × ℝ) :
    (fun v : E × ℝ => turned a (f v.1) v.2) =ᶠ[𝓝 w] (fun _ => 0) ∨
      ∃ k : ℤ, (fun v : E × ℝ => turned a (f v.1) v.2) =ᶠ[𝓝 w]
        fun v => f v.1 (v.2 - k * (2 * π)) := by
  set k := toIcoDiv two_pi_pos a w.2
  set m := toIcoMod two_pi_pos a w.2 with hm
  have hmem := toIcoMod_mem_Ico two_pi_pos a w.2
  have hmk : m = w.2 - k * (2 * π) := by
    rw [hm, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  rcases hmem.1.lt_or_eq with hlt | heq
  · refine Or.inr ⟨k, ?_⟩
    have hc : Continuous fun v : E × ℝ => v.2 - k * (2 * π) :=
      continuous_snd.sub continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show a < w.2 - k * (2 * π) by linarith [hlt.trans_eq hmk])
        (show w.2 - k * (2 * π) < a + 2 * π by linarith [hmem.2, hmk]))] with v hv
    have hv' : v.2 - k * (2 * π) ∈ Ico a (a + 2 * π) := Ioo_subset_Ico_self hv
    rw [turned, (toIcoMod_eq_iff two_pi_pos).2 ⟨hv', k, by rw [zsmul_eq_mul]; ring⟩]
  · refine Or.inl ?_
    have hc : Continuous fun v : E × ℝ => v.2 - k * (2 * π) :=
      continuous_snd.sub continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show a - min δ π < w.2 - k * (2 * π) by
        linarith [lt_min hδ pi_pos, heq.trans hmk])
        (show w.2 - k * (2 * π) < a + min δ π by linarith [lt_min hδ pi_pos, heq.trans hmk]))]
      with v hv
    have hv1 : a - min δ π < v.2 - k * (2 * π) := hv.1
    have hv2 : v.2 - k * (2 * π) < a + min δ π := hv.2
    have hπ := min_le_right δ π
    have hδ' := min_le_left δ π
    refine h0 _ _ ?_
    rcases le_or_gt a (v.2 - k * (2 * π)) with h | h
    · left
      rw [(toIcoMod_eq_iff two_pi_pos).2 ⟨⟨h, by linarith [pi_pos]⟩, k, by
        rw [zsmul_eq_mul]; ring⟩]
      linarith
    · right
      rw [(toIcoMod_eq_iff two_pi_pos (c := v.2 - k * (2 * π) + 2 * π)).2
        ⟨⟨by linarith [pi_pos], by linarith⟩, k - 1, by rw [zsmul_eq_mul]; push_cast; ring⟩]
      linarith

/-- Corners equally spaced from `start` to `stop`. -/
structure Chain where
  /-- The first angle. -/
  start : ℝ
  /-- The last angle. -/
  stop : ℝ
  /-- The number of steps. -/
  steps : ℕ
  /-- There is a step. -/
  steps_pos : 0 < steps
  /-- The interval is not a point. -/
  start_lt_stop : start < stop
  /-- With a step more at both sides it is shorter than a turn. -/
  short : stop - start + 2 * ((stop - start) / steps) < 2 * π

namespace Chain

variable (c : Chain)

/-- The distance of neighbouring corners. -/
def width : ℝ := (c.stop - c.start) / c.steps

/-- The start of the turn around the interval. -/
def base : ℝ := (c.start + c.stop) / 2 - π

theorem width_pos : 0 < c.width :=
  div_pos (sub_pos.2 c.start_lt_stop) (by exact_mod_cast c.steps_pos)

/-- The cut-off: one on the interval, zero further away from it than half a step. -/
def weight (θ : ℝ) : ℝ :=
  smoothTransition ((θ - (c.start - c.width / 2)) / (c.width / 2)) *
    smoothTransition ((c.stop + c.width / 2 - θ) / (c.width / 2))

theorem weight_mem (θ : ℝ) : c.weight θ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

theorem weight_eq_one {θ : ℝ} (hθ : θ ∈ Icc c.start c.stop) : c.weight θ = 1 := by
  have hw := c.width_pos
  rw [weight, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ (by linarith)]; linarith [hθ.2]
  · rw [le_div_iff₀ (by linarith)]; linarith [hθ.1]

theorem weight_eq_zero {θ : ℝ} (hθ : θ ≤ c.start - c.width / 2 ∨ c.stop + c.width / 2 ≤ θ) :
    c.weight θ = 0 := by
  have hw := c.width_pos
  rcases hθ with h | h
  · rw [weight, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), zero_mul]
  · rw [weight, smoothTransition.zero_of_nonpos (x := (c.stop + c.width / 2 - θ) / (c.width / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

theorem contDiff_weight : ContDiff ℝ ∞ c.weight :=
  (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

/-- The dip of the row on its turn. -/
def localDip (s θ : ℝ) : ℝ := c.weight θ * cornerProfile s (π * (θ - c.start) / c.width)

/-- The dip of the row, with period a turn. -/
def dip (s θ : ℝ) : ℝ := turned c.base (c.localDip s) θ

theorem localDip_eq_zero (s θ : ℝ)
    (h : θ < c.base + c.width / 2 ∨ c.base + 2 * π - c.width / 2 < θ) : c.localDip s θ = 0 := by
  have hs : c.stop - c.start + 2 * c.width < 2 * π := c.short
  unfold base at h
  rw [localDip, c.weight_eq_zero ?_, zero_mul]
  rcases h with h | h
  · left; linarith [c.width_pos]
  · right; linarith [c.width_pos]

theorem continuous_localDip : Continuous fun w : ℝ × ℝ => c.localDip w.1 w.2 := by
  have h : Continuous fun v : ℝ × ℝ => (v.1, π * (v.2 - c.start) / c.width) :=
    continuous_fst.prodMk ((continuous_const.mul (continuous_snd.sub continuous_const)).div_const _)
  have h1 : Continuous fun v : ℝ × ℝ => c.weight v.2 :=
    c.contDiff_weight.continuous.comp continuous_snd
  have h2 := continuous_cornerProfile.comp' h
  unfold localDip
  exact h1.mul h2

theorem contDiffAt_localDip {w : ℝ × ℝ} (hs : w.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => c.localDip w.1 w.2) w :=
  (c.contDiff_weight.comp contDiff_snd).contDiffAt.mul
    ((contDiffAt_cornerProfile (w := (w.1, π * (w.2 - c.start) / c.width)) hs).comp w
      (f := fun v : ℝ × ℝ => (v.1, π * (v.2 - c.start) / c.width))
      (contDiffAt_fst.prodMk ((contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_const)).div_const _)))

theorem continuous_dip : Continuous fun w : ℝ × ℝ => c.dip w.1 w.2 := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases turned_eventuallyEq (half_pos c.width_pos) c.localDip_eq_zero w with h | ⟨k, h⟩
  · exact continuousAt_const.congr h.symm
  · exact ((c.continuous_localDip.comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousAt).congr h.symm

theorem contDiffAt_dip {w : ℝ × ℝ} (hs : w.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => c.dip w.1 w.2) w := by
  rcases turned_eventuallyEq (half_pos c.width_pos) c.localDip_eq_zero w with h | ⟨k, h⟩
  · exact contDiffAt_const.congr_of_eventuallyEq h
  · exact ((c.contDiffAt_localDip (w := (w.1, w.2 - k * (2 * π))) hs).comp w
      (f := fun v : ℝ × ℝ => (v.1, v.2 - k * (2 * π)))
      (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))).congr_of_eventuallyEq h

theorem dip_periodic (s : ℝ) : Periodic (c.dip s) (2 * π) := turned_periodic _ _

theorem dip_mono {s s' : ℝ} (θ : ℝ) (h0 : 0 ≤ s) (h : s ≤ s') : c.dip s θ ≤ c.dip s' θ :=
  mul_le_mul_of_nonneg_left (cornerProfile_mono h0 h _) (c.weight_mem _).1

theorem dip_one (θ : ℝ) : c.dip 1 θ = 0 := by
  rw [dip, turned, localDip, cornerProfile_one, mul_zero]

theorem neg_one_lt_dip_zero (θ : ℝ) : -1 < c.dip 0 θ := by
  set m := toIcoMod two_pi_pos c.base θ
  set x := π * (m - c.start) / c.width
  have key : ∀ y : ℝ, 0 ≤ y → (1 / 2 : ℝ) ≤ √(1 / 3 + 2 / 3 * y) := fun y hy =>
    le_sqrt_of_sq_le (by linarith)
  have h1 := key _ (sqrt_nonneg (cos x ^ 2 + (0 : ℝ) ^ 2 * sin x ^ 2))
  have h2 : -(1 / 2 : ℝ) ≤ cornerProfile 0 x := by unfold cornerProfile; linarith
  have hw := c.weight_mem m
  show -1 < c.weight m * cornerProfile 0 x
  nlinarith [hw.1, hw.2]

theorem dip_of_mem {θ : ℝ} (s : ℝ) (hθ : θ ∈ Ico c.base (c.base + 2 * π)) :
    c.dip s θ = c.localDip s θ := turned_of_mem _ hθ

/-- Away from the interval the dip is zero. -/
theorem dip_eq_zero {θ : ℝ} (s : ℝ)
    (h : ∀ k : ℤ, θ + k * (2 * π) ∉ Ioo (c.start - c.width / 2) (c.stop + c.width / 2)) :
    c.dip s θ = 0 := by
  rw [dip, turned, localDip, c.weight_eq_zero ?_, zero_mul]
  have := h (-toIcoDiv two_pi_pos c.base θ)
  rw [show θ + ((-toIcoDiv two_pi_pos c.base θ : ℤ) : ℝ) * (2 * π) =
    toIcoMod two_pi_pos c.base θ by rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring]
    at this
  simpa only [mem_Ioo, not_and_or, not_lt] using this

theorem isDip : IsDip c.dip :=
  ⟨c.continuous_dip, fun _ hw => c.contDiffAt_dip hw.ne', c.dip_periodic,
    fun _ _ θ => c.dip_mono θ, c.dip_one, c.neg_one_lt_dip_zero⟩

end Chain

/-- The stage of the push at a depth: one from the depth `1/3` on. -/
def collarStage (r : ℝ) : ℝ := smoothTransition (3 * r)

/-- The push of a collar along a dip: at depth `r` and angle `θ` it is at `r + G θ / 8`. -/
def collarPush (G : ℝ → ℝ → ℝ) (z : ℂ) : ℂ :=
  ((z.re + G (collarStage z.re) z.im / 8 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I

@[simp] theorem collarPush_re (G : ℝ → ℝ → ℝ) (z : ℂ) :
    (collarPush G z).re = z.re + G (collarStage z.re) z.im / 8 := by simp [collarPush]

@[simp] theorem collarPush_im (G : ℝ → ℝ → ℝ) (z : ℂ) : (collarPush G z).im = z.im := by
  simp [collarPush]

namespace IsDip

variable {G : ℝ → ℝ → ℝ} (hG : IsDip G)
include hG

theorem collarPush_periodic (z : ℂ) :
    collarPush G (z + Surface.collarTurn) = collarPush G z + Surface.collarTurn := by
  apply Complex.ext
  · simp [show G (collarStage z.re) (z.im + 2 * π) = G (collarStage z.re) z.im from hG.periodic _ _]
  · simp

theorem collarPush_eq {z : ℂ} (hz : 1 / 3 ≤ z.re) : collarPush G z = z := by
  have h : collarStage z.re = 1 := smoothTransition.one_of_one_le (by linarith)
  exact Complex.ext (by simp [h, hG.apply_one]) (by simp)

theorem strictMonoOn_push (θ : ℝ) :
    StrictMonoOn (fun r => r + G (collarStage r) θ / 8) (Ici 0) := fun r _ r' _ h => by
  have h' := hG.mono (collarStage r) (collarStage r') θ (smoothTransition.nonneg _)
    (smoothTransition.monotone (by linarith))
  show r + G (collarStage r) θ / 8 < r' + G (collarStage r') θ / 8
  linarith

theorem contDiffAt_collarPush {z : ℂ} (hz : 0 < z.re) : ContDiffAt ℝ ∞ (collarPush G) z := by
  have hs : 0 < collarStage z.re := smoothTransition.pos_of_pos (by linarith)
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (collarStage w.re, w.im)) z :=
    ((smoothTransition.contDiff.comp (contDiff_const.mul Complex.reCLM.contDiff)).prodMk
      Complex.imCLM.contDiff).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => w.re + G (collarStage w.re) w.im / 8) z :=
    Complex.reCLM.contDiff.contDiffAt.add
      (((hG.contDiffAt (collarStage z.re, z.im) hs).comp z h1).div_const 8)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z h2).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const).contDiffAt

theorem det_collarPush_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (fderiv ℝ (collarPush G) z).det := by
  have hd := ((hG.contDiffAt_collarPush hz).differentiableAt (by simp)).hasFDerivAt
  set T := fderiv ℝ (collarPush G) z
  have him : Complex.imCLM.comp T = Complex.imCLM :=
    (Complex.imCLM.hasFDerivAt.comp z hd).unique
      (Complex.imCLM.hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun w => collarPush_im G w))
  have hre : 1 ≤ (T 1).re := by
    have hl : HasDerivAt (fun r : ℝ => (r : ℂ) + (z.im : ℂ) * Complex.I) 1 z.re :=
      ((hasDerivAt_id z.re).ofReal_comp).add_const _
    have h1 : HasDerivAt (fun r : ℝ => r + G (collarStage r) z.im / 8) (T 1).re z.re := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.re
        (hd.comp_hasDerivAt_of_eq z.re hl (Complex.re_add_im z).symm)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      simp
    have h2 : HasDerivAt (fun r : ℝ => G (collarStage r) z.im / 8) ((T 1).re - 1) z.re := by
      refine (h1.sub (hasDerivAt_id z.re)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      simp
    have hm : Monotone fun r : ℝ => G (collarStage r) z.im / 8 := fun r r' h => by
      have := hG.mono (collarStage r) (collarStage r') z.im (smoothTransition.nonneg _)
        (smoothTransition.monotone (by linarith))
      show G (collarStage r) z.im / 8 ≤ G (collarStage r') z.im / 8
      linarith
    have := hm.deriv_nonneg (x := z.re)
    rw [h2.deriv] at this
    linarith
  show 0 < LinearMap.det (T : ℂ →ₗ[ℝ] ℂ)
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h1 : (T 1).im = 0 := by
    have := congrArg (fun A : ℂ →L[ℝ] ℝ => A 1) him; simpa using this
  have h2 : (T Complex.I).im = 1 := by
    have := congrArg (fun A : ℂ →L[ℝ] ℝ => A Complex.I) him; simpa using this
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, h1, h2]
  linarith

theorem collarPush_mem_iff {z : ℂ} (hz : 0 ≤ z.re) : (collarPush G z).re < 1 ↔ z.re < 1 := by
  have h := (hG.strictMonoOn_push z.im).lt_iff_lt (a := z.re) (b := 1) hz (zero_le_one' ℝ)
  have h1 : collarStage 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  simpa [h1, hG.apply_one] using h

/-- The collar goes onto what lies between the dip at stage zero and depth one. -/
theorem image_collarPush :
    collarPush G '' Surface.collarStrip = {w | G 0 w.im / 8 < w.re ∧ w.re < 1} := by
  have h0 : collarStage 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, (hG.collarPush_mem_iff hz.1.le).2 hz.2⟩
    have := (hG.strictMonoOn_push z.im) self_mem_Ici (show z.re ∈ Ici 0 from hz.1.le) hz.1
    simpa [h0] using this
  · rintro ⟨h1, h2⟩
    have hc : Continuous fun r : ℝ => r + G (collarStage r) w.im / 8 :=
      continuous_id.add ((hG.continuous.comp ((smoothTransition.continuous.comp
        (continuous_const.mul continuous_id)).prodMk continuous_const)).div_const 8)
    have h1' : collarStage 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    obtain ⟨r, hr, he⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hc.continuousOn
      (show w.re ∈ Ioo _ _ by simp only [h0, h1', hG.apply_one]; exact ⟨by linarith, by linarith⟩)
    refine ⟨(r : ℂ) + (w.im : ℂ) * Complex.I, by simpa [Surface.collarStrip] using hr, ?_⟩
    exact Complex.ext (by simpa using he) (by simp)

theorem neg_lt_collarPush_re {z : ℂ} (hz : 0 ≤ z.re) : -(1 / 8) < (collarPush G z).re := by
  have h0 := hG.neg_one_lt z.im
  have := hG.mono 0 (collarStage z.re) z.im le_rfl (smoothTransition.nonneg _)
  rw [collarPush_re]
  linarith

end IsDip

end FarFloer.Sutured

end
