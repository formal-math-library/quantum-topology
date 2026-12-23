/-
The double of an open Riemann surface with collars at its ends.
-/
import Canon.Lemmas.Surface.CapOff.Double
import Canon.Lemmas.Surface.EndCollars
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The double of a surface with collars

The ends of the surface are pushed to the depth `1/8` of their collars, where they become a regular
level, and the double of that sublevel set is taken.  The push is chosen so that in the collar it is
`s ↦ 1/8 + s²` near the end, hence the depth continues to a coordinate `s` across the level, and
the two copies of each collar form a band on which the exchange of the copies is the reflection.

## Main results

* `FarFloer.Sutured.exists_endCollarsDouble`: the double, with its two copies and its bands.
-/

noncomputable section

open Set Filter Function Topology Surface
open scoped Manifold ContDiff

namespace FarFloer.Sutured

namespace EndDouble

/-! ### The real functions -/

/-- Zero for `|s| ≤ 1/4`, one for `|s| ≥ 3/4`. -/
def weight (s : ℝ) : ℝ := Real.smoothTransition (2 * s ^ 2 - 1 / 8)

theorem weight_zero {s : ℝ} (h : s ^ 2 ≤ 1 / 16) : weight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem weight_one {s : ℝ} (h : 9 / 16 ≤ s ^ 2) : weight s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem weight_mem (s : ℝ) : weight s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

theorem weight_neg (s : ℝ) : weight (-s) = weight s := by simp [weight]

/-- The push of the depth. -/
def push (s : ℝ) : ℝ := (1 - weight s) * (1 / 8 + s ^ 2) + weight s * |s|

theorem push_neg (s : ℝ) : push (-s) = push s := by simp [push, weight_neg]

theorem push_small {s : ℝ} (h : s ^ 2 ≤ 1 / 16) : push s = 1 / 8 + s ^ 2 := by
  simp [push, weight_zero h]

theorem push_zero : push 0 = 1 / 8 := by simpa using push_small (s := 0) (by norm_num)

theorem push_large {s : ℝ} (h : 3 / 4 ≤ s) : push s = s := by
  simp [push, weight_one (by nlinarith : 9 / 16 ≤ s ^ 2), abs_of_nonneg (by linarith : 0 ≤ s)]

theorem push_lt_one {s : ℝ} (h : |s| < 1) : push s < 1 := by
  rcases le_or_gt (9 / 16 : ℝ) (s ^ 2) with h' | h'
  · simpa [push, weight_one h'] using h
  · obtain ⟨h0, h1⟩ := weight_mem s
    have hs : |s| < 3 / 4 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    unfold push
    nlinarith [mul_le_mul_of_nonneg_left hs.le h0,
      mul_le_mul_of_nonneg_left (show 1 / 8 + s ^ 2 ≤ 3 / 4 by linarith)
        (show 0 ≤ 1 - weight s by linarith)]

theorem push_pos (s : ℝ) : 0 < push s := by
  obtain ⟨h0, h1⟩ := weight_mem s
  unfold push
  rcases le_or_gt (weight s) (1 / 2) with h | h
  · nlinarith [abs_nonneg s, sq_nonneg s]
  · rcases eq_or_ne s 0 with rfl | hs
    · norm_num [weight_zero (s := 0) (by norm_num)] at h
    · nlinarith [abs_pos.2 hs, sq_nonneg s]

theorem contDiff_push : ContDiff ℝ ∞ push := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · refine (show ContDiffAt ℝ ∞ (fun t : ℝ => 1 / 8 + t ^ 2) 0 from
      contDiffAt_const.add (contDiffAt_id.pow 2)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const
      (show (0 : ℝ) ^ 2 < 1 / 16 by norm_num)] with t ht using push_small ht.le
  · exact ((contDiffAt_const.sub contDiff_weight.contDiffAt).mul
      (contDiffAt_const.add (contDiffAt_id.pow 2))).add
      (contDiff_weight.contDiffAt.mul ((contDiffAt_norm ℝ hs).congr_of_eventuallyEq
        (Eventually.of_forall fun t => (Real.norm_eq_abs t).symm)))

theorem exists_hasDerivAt_push {s : ℝ} (h : 0 < s) : ∃ d, 0 < d ∧ HasDerivAt push d s := by
  have hw : HasDerivAt weight (deriv weight s) s :=
    (contDiff_weight.differentiable (by simp) s).hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => |t|) 1 s :=
    (hasDerivAt_id s).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds h] with t ht using abs_of_pos ht)
  have hd := ((hw.const_sub 1).fun_mul ((hasDerivAt_pow 2 s).const_add (1 / 8))).fun_add
    (hw.fun_mul ha)
  refine ⟨_, ?_, hd⟩
  obtain ⟨h0, h1⟩ := weight_mem s
  have key : 0 ≤ deriv weight s * (s - 1 / 8 - s ^ 2) := by
    rcases lt_or_ge (s ^ 2) (1 / 16) with hl | hl
    · have : weight =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const hl] with t ht
          using weight_zero ht.le
      simp [this.deriv_eq]
    · rcases lt_or_ge (9 / 16) (s ^ 2) with hu | hu
      · have : weight =ᶠ[𝓝 s] fun _ => 1 := by
          filter_upwards [(continuous_pow 2).continuousAt.eventually_const_lt hu] with t ht
            using weight_one ht.le
        simp [this.deriv_eq]
      · refine mul_nonneg ?_ ?_
        · have hin : HasDerivAt (fun t : ℝ => 2 * t ^ 2 - 1 / 8) (4 * s) s :=
            (((hasDerivAt_pow 2 s).const_mul (2 : ℝ)).sub_const (1 / 8)).congr_deriv
              (by push_cast; ring)
          have hst := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
            (2 * s ^ 2 - 1 / 8) |>.hasDerivAt
          have hcomp : HasDerivAt weight _ s := hst.comp s hin
          rw [hcomp.deriv]
          exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by linarith)
        · have ha' : 1 / 4 ≤ s := by nlinarith
          have hb' : s ≤ 3 / 4 := by nlinarith
          nlinarith
  rw [abs_of_pos h]
  push_cast
  rcases le_or_gt (weight s) (1 / 2) with h' | h'
  · nlinarith
  · nlinarith

theorem push_strictMonoOn : StrictMonoOn push (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_push.continuous.continuousOn fun s hs => by
    rw [interior_Ici] at hs
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_push hs
    rwa [h.deriv]

theorem eighth_lt_push {s : ℝ} (h : s ≠ 0) : 1 / 8 < push s := by
  rw [← push_zero]
  rcases lt_or_gt_of_ne h with h | h
  · exact push_neg s ▸ push_strictMonoOn self_mem_Ici (mem_Ici.2 (neg_pos.2 h).le) (neg_pos.2 h)
  · exact push_strictMonoOn self_mem_Ici (mem_Ici.2 h.le) h

theorem eighth_le_push (s : ℝ) : 1 / 8 ≤ push s := by
  rcases eq_or_ne s 0 with rfl | h
  · rw [push_zero]
  · exact (eighth_lt_push h).le

theorem exists_push_eq {r : ℝ} (h : r ∈ Ioo (1 / 8 : ℝ) 1) : ∃ s ∈ Ioo (0 : ℝ) 1, push s = r := by
  have := intermediate_value_Ioo zero_le_one contDiff_push.continuous.continuousOn
  rw [push_zero, push_large (by norm_num : (3 / 4 : ℝ) ≤ 1)] at this
  exact this h

/-- The function on the collar whose zero level is the depth `1/8`. -/
def levelFun (r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (4 * r - 1)) * (1 / 8 - r) - Real.smoothTransition (4 * r - 1)

theorem contDiff_levelFun : ContDiff ℝ ∞ levelFun := by
  have h : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (4 * r - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul (contDiff_const.sub contDiff_id)).sub h

theorem levelFun_small {r : ℝ} (h : r ≤ 1 / 4) : levelFun r = 1 / 8 - r := by
  simp [levelFun, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * r - 1 ≤ 0)]

theorem levelFun_large {r : ℝ} (h : 1 / 2 ≤ r) : levelFun r = -1 := by
  simp [levelFun, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * r - 1)]

theorem levelFun_neg_iff {r : ℝ} : levelFun r < 0 ↔ 1 / 8 < r := by
  constructor
  · intro h
    by_contra! h'
    rw [levelFun_small (by linarith)] at h
    linarith
  · intro h
    have h0 := Real.smoothTransition.nonneg (4 * r - 1)
    have h1 := Real.smoothTransition.le_one (4 * r - 1)
    unfold levelFun
    rcases le_or_gt (Real.smoothTransition (4 * r - 1)) (1 / 2) with h' | h'
    · nlinarith
    · nlinarith

theorem levelFun_eq_zero_iff {r : ℝ} : levelFun r = 0 ↔ r = 1 / 8 := by
  refine ⟨fun h => ?_, fun h => by rw [h, levelFun_small (by norm_num)]; norm_num⟩
  rcases lt_trichotomy r (1 / 8) with h' | h' | h'
  · rw [levelFun_small (by linarith)] at h
    linarith
  · exact h'
  · exact absurd h (levelFun_neg_iff.2 h').ne

theorem levelFun_push_nonpos (s : ℝ) : levelFun (push s) ≤ 0 := by
  rcases (eighth_le_push s).lt_or_eq with h | h
  · exact (levelFun_neg_iff.2 h).le
  · rw [levelFun_eq_zero_iff.2 h.symm]

/-- The coordinate of the double along a band. -/
def sheet (s : ℝ) : ℝ :=
  if 0 ≤ s then √(0 - levelFun (push s)) else -√(0 - levelFun (push s))

theorem sheet_sq (s : ℝ) : sheet s ^ 2 = 0 - levelFun (push s) := by
  have h := levelFun_push_nonpos s
  unfold sheet
  split_ifs
  · exact Real.sq_sqrt (by linarith)
  · rw [neg_sq, Real.sq_sqrt (by linarith)]

theorem sheet_pos {s : ℝ} (h : 0 < s) : 0 < sheet s := by
  rw [sheet, if_pos h.le]
  exact Real.sqrt_pos.2 (by linarith [levelFun_neg_iff.2 (eighth_lt_push h.ne')])

theorem sheet_neg {s : ℝ} (h : s < 0) : sheet s < 0 := by
  rw [sheet, if_neg h.not_ge]
  exact neg_neg_of_pos (Real.sqrt_pos.2 (by linarith [levelFun_neg_iff.2 (eighth_lt_push h.ne)]))

theorem sheet_small {s : ℝ} (h : s ^ 2 ≤ 1 / 16) : sheet s = s := by
  have : 0 - levelFun (push s) = s ^ 2 := by
    rw [push_small h, levelFun_small (by linarith)]
    ring
  rw [sheet, this, Real.sqrt_sq_eq_abs]
  split_ifs with hs
  · exact abs_of_nonneg hs
  · rw [abs_of_neg (not_le.1 hs), neg_neg]

theorem sheet_odd (s : ℝ) : sheet (-s) = -sheet s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · simp [sheet, push_neg, h.le, h.not_ge]
  · simp [sheet_small (s := 0) (by norm_num)]
  · simp [sheet, push_neg, h.le, h.not_ge]

theorem contDiff_sheet : ContDiff ℝ ∞ sheet := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_pow 2).continuousAt.eventually_lt_const
      (show (0 : ℝ) ^ 2 < 1 / 16 by norm_num)] with t ht using sheet_small ht.le
  · have hr : ContDiffAt ℝ ∞ (fun t => √(0 - levelFun (push t))) s :=
      (contDiffAt_const.sub (contDiff_levelFun.comp contDiff_push).contDiffAt).sqrt
        (by linarith [levelFun_neg_iff.2 (eighth_lt_push hs)] : 0 - levelFun (push s) ≠ 0)
    rcases lt_or_gt_of_ne hs with h | h
    · refine hr.neg.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds h] with t ht using if_neg ht.not_ge
    · refine hr.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h] with t ht using if_pos ht.le

/-- The push on the collar. -/
def pushC (z : ℂ) : ℂ := (push z.re : ℂ) + (z.im : ℂ) * Complex.I

@[simp] theorem pushC_re (z : ℂ) : (pushC z).re = push z.re := by simp [pushC]

@[simp] theorem pushC_im (z : ℂ) : (pushC z).im = z.im := by simp [pushC]

theorem contDiff_pushC : ContDiff ℝ ∞ pushC :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_push.comp Complex.reCLM.contDiff)).add
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)

theorem det_fderiv_pushC (z : ℂ) : (fderiv ℝ pushC z).det = deriv push z.re := by
  have h1 : HasFDerivAt (fun w : ℂ => push w.re) (deriv push z.re • Complex.reCLM) z :=
    (contDiff_push.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
      Complex.reCLM.hasFDerivAt
  have h : HasFDerivAt pushC ((deriv push z.re • Complex.reCLM).smulRight (1 : ℂ) +
      Complex.imCLM.smulRight Complex.I) z := by
    refine ((h1.smul_const (1 : ℂ)).add (Complex.imCLM.hasFDerivAt.smul_const Complex.I))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [pushC]
  rw [h.fderiv, CapOff.det_complex_eq]
  simp

theorem pushC_mem {z : ℂ} (hz : |z.re| < 1) : pushC z ∈ collarStrip :=
  ⟨by simpa using push_pos z.re, by simpa using push_lt_one hz⟩

theorem abs_re_lt {z : ℂ} (hz : z ∈ collarStrip) : |z.re| < 1 :=
  abs_lt.2 ⟨by linarith [hz.1], hz.2⟩

end EndDouble

open EndDouble

/-- **The double of a surface with end collars.**  Two copies of the surface, exchanged by an
involution, and a band through each pair of ends, joined into a compact Riemann surface: the band
continues the collar to negative depths, and on it the involution reflects the depth. -/
theorem exists_endCollarsDouble {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [SecondCountableTopology S] {ι : Type} [Finite ι] (K : EndCollars S ι) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y) (j : S → Y) (τ : Y → Y) (band : ι → ℂ → Y),
      IsOpenEmbedding j ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j ∧
      (∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j p : ℂ →L[ℝ] ℂ).det) ∧
      Involutive τ ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ τ ∧
      (∀ i, ∀ z ∈ collarStrip, band i z = j (K.map i z)) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (band i) {z | |z.re| < 1}) ∧
      (∀ i, ∀ z : ℂ, |z.re| < 1 →
        0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (band i) z : ℂ →L[ℝ] ℂ).det) ∧
      (∀ i, ∀ z : ℂ, |z.re| < 1 → τ (band i z) = band i (-(starRingEnd ℂ) z)) ∧
      (∀ i i', ∀ z w : ℂ, |z.re| < 1 → |w.re| < 1 →
        (band i z = band i' w ↔ i = i' ∧ z.re = w.re ∧ Circle.exp z.im = Circle.exp w.im)) ∧
      (∀ p, τ (j p) ∉ range j) ∧
      (∀ y, y ∈ range j ∨ τ y ∈ range j ∨ ∃ i, ∃ θ : ℝ, band i (θ * Complex.I) = y) := by
  classical
  have hstrip := isOpen_collarStrip
  -- the function on the surface
  set h : S → ℝ := K.glue (fun _ z => levelFun z.re) (fun _ => -1) with hh_def
  have hper : ∀ (_ : ι) (z : ℂ), levelFun (z + collarTurn).re = levelFun z.re := fun _ z => by simp
  have hmap : ∀ i, ∀ z ∈ collarStrip, h (K.map i z) = levelFun z.re := fun i z hz =>
    K.glue_map hper _ i hz
  have hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h :=
    K.contMDiff_glue hper
      (fun _ => (contDiff_levelFun.comp Complex.reCLM.contDiff).contMDiff.contMDiffOn)
      contMDiff_const (by norm_num : (1 / 2 : ℝ) < 1) fun _ z _ hz => levelFun_large hz
  have hout : ∀ p, p ∉ K.below 1 → h p = -1 := fun p hp => K.glue_of_notMem hp
  have hreg : ∀ p, h p = 0 → CapOff.IsRegularPoint h p := by
    intro p hp
    have hpb : p ∈ K.below 1 := by
      by_contra hn
      rw [hout p hn] at hp
      norm_num at hp
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hpb
    have hz1 : z ∈ collarStrip := EndCollars.mem_strip le_rfl hz
    rw [hmap i z hz1, levelFun_eq_zero_iff] at hp
    set φ := chartAt ℂ (K.map i z) with hφ
    intro h0
    have hdK : DifferentiableAt ℝ (φ ∘ K.map i) z := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (φ ∘ K.map i) z :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).contMDiffAt
          (φ.open_source.mem_nhds (mem_chart_source ℂ _))).comp z
          ((K.contMDiffOn i).contMDiffAt (hstrip.mem_nhds hz1))
      exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
    have hdh : DifferentiableAt ℝ (h ∘ φ.symm) (φ (K.map i z)) :=
      ((CapOff.contDiffOn_comp_symm hh (chart_mem_atlas ℂ _)).contDiffAt
        (φ.open_target.mem_nhds (φ.map_source (mem_chart_source ℂ _)))).differentiableAt (by simp)
    have hev : (fun w : ℂ => 1 / 8 - Complex.reCLM w) =ᶠ[𝓝 z] (h ∘ φ.symm) ∘ (φ ∘ K.map i) := by
      filter_upwards [hstrip.mem_nhds hz1, Complex.continuous_re.continuousAt.eventually_lt_const
        (show z.re < 1 / 4 by linarith), ((K.contMDiffOn i).continuousOn.continuousAt
          (hstrip.mem_nhds hz1)).eventually (φ.open_source.mem_nhds (mem_chart_source ℂ _))]
        with w hw hw' hwφ
      show 1 / 8 - w.re = h (φ.symm (φ (K.map i w)))
      rw [φ.left_inv hwφ, hmap i w hw, levelFun_small hw'.le]
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z hdh hdK, show fderiv ℝ (h ∘ φ.symm) ((φ ∘ K.map i) z) = 0 from h0,
      ContinuousLinearMap.zero_comp, fderiv_const_sub, ContinuousLinearMap.fderiv] at h1
    simpa using DFunLike.congr_fun h1 1
  have hcpt : IsCompact (h ⁻¹' Iic 0) := by
    refine (K.isCompact_compl (1 / 8) ⟨by norm_num, by norm_num⟩).of_isClosed_subset
      (isClosed_Iic.preimage hh.continuous) fun p (hp : h p ≤ 0) hb => ?_
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hb
    rw [hmap i z (EndCollars.mem_strip (by norm_num) hz), levelFun_small (by linarith [hz.2])] at hp
    linarith [hz.2]
  -- the double
  have hclosed : IsClosed {x : S × ℝ | x.2 ^ 2 = 0 - h x.1} :=
    isClosed_eq (continuous_snd.pow 2) (continuous_const.sub (hh.continuous.comp continuous_fst))
  obtain ⟨m, hm⟩ := (hcpt.image hh.continuous).bddBelow
  have hX : IsCompact {x : S × ℝ | x.2 ^ 2 = 0 - h x.1} := by
    refine (hcpt.prod (isCompact_Icc (a := -√(-m)) (b := √(-m)))).of_isClosed_subset
      hclosed fun x hx => ?_
    have hx' : x.2 ^ 2 = 0 - h x.1 := hx
    have hxc : h x.1 ≤ 0 := by nlinarith
    exact ⟨hxc, abs_le.1 (Real.abs_le_sqrt (by
      linarith [hm (mem_image_of_mem h (show x.1 ∈ h ⁻¹' Iic 0 from hxc))]))⟩
  have hYc : CompactSpace (CapOff.Double h 0) := isCompact_iff_compactSpace.1 hX
  have hcharts : ∀ x : CapOff.Double h 0, ∃ C : CapOff.DoubleChart h 0 (-1), x.1 ∈ C.dom := by
    intro x
    rcases lt_trichotomy x.1.2 0 with ht | ht | ht
    · exact ⟨CapOff.sheetChart 0 (-1) hh (chart_mem_atlas ℂ x.1.1) (-1) Complex.conjCLE
        (by norm_num) (by rw [CapOff.det_complex_eq]; simp) (fun h0 => absurd h0 (by norm_num)),
        mem_chart_source ℂ _, by linarith⟩
    · have hxc : h x.1.1 = 0 := by
        have := x.2
        rw [ht] at this
        linarith [this]
      obtain ⟨C, hC⟩ := CapOff.exists_edgeChart (a := -1) (by norm_num) hh hxc (hreg _ hxc)
      exact ⟨C, (show x.1 = (x.1.1, 0) from Prod.ext rfl ht) ▸ hC⟩
    · exact ⟨CapOff.sheetChart 0 (-1) hh (chart_mem_atlas ℂ x.1.1) 1
        (ContinuousLinearEquiv.refl ℝ ℂ) (by norm_num) (by rw [CapOff.det_complex_eq]; simp)
        (fun _ _ => rfl), mem_chart_source ℂ _, by linarith⟩
  choose C hCx using hcharts
  set ch : CapOff.Double h 0 → OpenPartialHomeomorph (CapOff.Double h 0) ℂ :=
    fun x => (C x).chart x with hch
  obtain ⟨cs, hR, hcs⟩ := Manifold.exists_riemannSurface_of_positiveCharts ch
    (fun x => hCx x) (fun x y => (C x).contDiffOn_transition (C y) x y)
    fun x y => (C x).det_transition_pos (C y) x y
  -- the given charts are smooth and keep the orientation
  have hchs : ∀ x, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x) (ch x).source := by
    intro x p hp
    have hz : chartAt ℂ p p ∈ ((chartAt ℂ p).symm.trans (ch x)).source :=
      CapOff.mem_symm_trans (mem_chart_source ℂ p) hp
    refine (contMDiffAt_iff.2 ⟨(ch x).continuousAt hp, ?_⟩).contMDiffWithinAt
    simpa [contDiffWithinAt_univ, comp_def, chartAt_self_eq] using
      ((hcs x p).2.1.contDiffAt
        (((chartAt ℂ p).symm.trans (ch x)).open_source.mem_nhds hz))
  have hchsymm : ∀ x, ∀ u ∈ (ch x).target,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x).symm u ∧
        0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ch x).symm u : ℂ →L[ℝ] ℂ).det := by
    intro x u hu
    set q := (ch x).symm u with hq
    have hz : u ∈ ((ch x).symm.trans (chartAt ℂ q)).source := ⟨hu, mem_chart_source ℂ q⟩
    have hd := (hcs x q).1.contDiffAt
      (((ch x).symm.trans (chartAt ℂ q)).open_source.mem_nhds hz)
    have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x).symm u := by
      refine contMDiffAt_iff.2 ⟨(ch x).continuousAt_symm hu, ?_⟩
      simpa [contDiffWithinAt_univ, comp_def, chartAt_self_eq, ← hq] using hd
    refine ⟨hs, ?_⟩
    rw [(hs.mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, chartAt_self_eq, ← hq]
    exact (hcs x q).2.2 u hz
  have hval : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞
      (Subtype.val : CapOff.Double h 0 → S × ℝ) := by
    intro x
    refine (((C x).contMDiffOn_param.contMDiffAt
      ((C x).isOpen_range.mem_nhds ((ch x).map_source (hCx x)))).comp x
      ((hchs x).contMDiffAt ((ch x).open_source.mem_nhds (hCx x)))).congr_of_eventuallyEq ?_
    filter_upwards [(ch x).open_source.mem_nhds (hCx x)] with y hy
    exact ((C x).param_coord _ hy y.2).symm
  -- smoothness of a map into the double is that of its two coordinates
  have hcrit : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
      (F : M → CapOff.Double h 0) (z : M),
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ (fun u => (F u).1) z →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z := by
    intro M _ _ F z hF
    set x := F z
    have hFc : ContinuousAt F z := IsInducing.subtypeVal.continuousAt_iff.2 hF.continuousAt
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u => (C x).coord (F u).1) z :=
      ((C x).contMDiffOn_coord.contMDiffAt ((C x).isOpen_dom.mem_nhds (hCx x))).comp z hF
    refine ((hchsymm x _ ((ch x).map_source (hCx x))).1.comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [hFc.eventually ((ch x).open_source.mem_nhds (hCx x))] with u hu
    exact ((ch x).left_inv hu).symm
  -- the Jacobian of such a map
  have hdet : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [RiemannSurface M]
      (F : M → CapOff.Double h 0) (z : M),
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ (fun u => (F u).1) z →
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u => (C (F z)).coord (F u).1) z : ℂ →L[ℝ] ℂ).det →
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z : ℂ →L[ℝ] ℂ).det := by
    intro M _ _ _ F z hF hpos
    set x := F z
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u => (C x).coord (F u).1) z :=
      ((C x).contMDiffOn_coord.contMDiffAt ((C x).isOpen_dom.mem_nhds (hCx x))).comp z hF
    obtain ⟨hs, hsd⟩ := hchsymm x ((C x).coord (F z).1) ((ch x).map_source (hCx x))
    have hev : F =ᶠ[𝓝 z] (ch x).symm ∘ fun u => (C x).coord (F u).1 := by
      filter_upwards [(IsInducing.subtypeVal.continuousAt_iff.2 hF.continuousAt).eventually
        ((ch x).open_source.mem_nhds (hCx x))] with u hu
      exact ((ch x).left_inv hu).symm
    have h2 := FloerAnalysis.det_mfderiv_comp (g := (ch x).symm)
      (f := fun u => (C x).coord (F u).1) (x := z) (hs.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq]
    exact h2 ▸ mul_pos hsd hpos
  have hsign : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [RiemannSurface M]
      (F : M → CapOff.Double h 0) (z : M),
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ (fun u => (F u).1) z →
      0 < (F z).1.2 * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u => (F u).1.1) z : ℂ →L[ℝ] ℂ).det →
      ∀ x, F z ∈ (ch x).source →
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u => (C x).coord (F u).1) z : ℂ →L[ℝ] ℂ).det := by
    intro M _ _ _ F z hF hpos x hx
    have hw : (C x).coord (F z).1 ∈ (C x).range' := (ch x).map_source hx
    have hpw : (C x).param ((C x).coord (F z).1) = (F z).1 := (C x).param_coord _ hx (F z).2
    have ht : (F z).1.2 ≠ 0 := fun h0 => by simp [h0] at hpos
    have hs := (C x).sign _ hw (by rw [hpw]; exact ht)
    rw [hpw] at hs
    set φ := chartAt ℂ (F z).1.1
    set P : ℂ → S := fun w => ((C x).param w).1
    have hPw : P ((C x).coord (F z).1) = (F z).1.1 := congrArg Prod.fst hpw
    have hP : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ((C x).coord (F z).1) :=
      (contMDiffAt_fst.comp _ ((C x).contMDiffOn_param.contMDiffAt
        ((C x).isOpen_range.mem_nhds hw))).mdifferentiableAt (by simp)
    have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (F z).1.1 :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)
    have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u => (C x).coord (F u).1) z :=
      (((C x).contMDiffOn_coord.contMDiffAt ((C x).isOpen_dom.mem_nhds hx)).comp z
        hF).mdifferentiableAt (by simp)
    have hev : (fun u => (F u).1.1) =ᶠ[𝓝 z] P ∘ fun u => (C x).coord (F u).1 := by
      filter_upwards [(IsInducing.subtypeVal.continuousAt_iff.2 hF.continuousAt).eventually
        ((ch x).open_source.mem_nhds hx)] with u hu
      exact (congrArg Prod.fst ((C x).param_coord _ hu (F u).2)).symm
    have h3 := FloerAnalysis.det_mfderiv_comp (g := P) (f := fun u => (C x).coord (F u).1)
      (x := z) hP hg
    rw [← hev.mfderiv_eq] at h3
    have h4 := FloerAnalysis.det_mfderiv_comp (g := φ) (by rw [hPw]; exact hφ) hP
    rw [mfderiv_eq_fderiv, hPw] at h4
    have h5 : 0 < (F z).1.2 * ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (F z).1.1 : ℂ →L[ℝ] ℂ).det *
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ((C x).coord (F z).1) : ℂ →L[ℝ] ℂ).det) := h4 ▸ hs
    have hφd := FloerAnalysis.det_mfderiv_chartAt_pos (mem_chart_source ℂ (F z).1.1)
    rw [h3, ← mul_assoc] at hpos
    refine pos_of_mul_pos_right hpos (le_of_lt (pos_of_mul_pos_right ?_ hφd.le))
    rw [← mul_left_comm]
    exact h5
  -- the push of the surface
  set fC : ι → ℂ → S := fun i z =>
    K.map i ((push z.re : ℂ) + ((Circle.exp z.im : ℂ).arg : ℂ) * Complex.I) with hfC
  have hfper : ∀ i z, fC i (z + collarTurn) = fC i z := fun i z => by
    have h1 : Circle.exp (z + collarTurn).im = Circle.exp z.im := by
      rw [Complex.add_im, collarTurn_im, Circle.exp_add, Circle.exp_two_pi, mul_one]
    have h2 : (z + collarTurn).re = z.re := by simp
    simp only [hfC, h1, h2]
  have hfeq : ∀ i, ∀ z ∈ collarStrip, fC i z = K.map i (pushC z) := by
    intro i z hz
    have h1 := pushC_mem (abs_re_lt hz)
    refine (K.eq_iff i i _ ⟨?_, ?_⟩ _ h1).2 ⟨rfl, by simp, ?_⟩
    · simpa using h1.1
    · simpa using h1.2
    · simp [Circle.exp_arg, -Circle.coe_exp]
  set f : S → S := K.glue fC id with hf_def
  have hfmap : ∀ i, ∀ z ∈ collarStrip, f (K.map i z) = K.map i (pushC z) := fun i z hz =>
    (K.glue_map hfper _ i hz).trans (hfeq i z hz)
  have hpushS : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => K.map i (pushC z))
      {z | |z.re| < 1} := fun i =>
    (K.contMDiffOn i).comp contDiff_pushC.contMDiff.contMDiffOn fun z hz => pushC_mem hz
  have hfid : ∀ i, ∀ z ∈ collarStrip, (3 / 4 : ℝ) ≤ z.re → fC i z = id (K.map i z) := by
    intro i z hz hz'
    rw [hfeq i z hz, id, show pushC z = z from Complex.ext (by simp [push_large hz']) (by simp)]
  have hfs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f :=
    K.contMDiff_glue hfper (fun i => ((hpushS i).mono fun z hz => abs_re_lt hz).congr (hfeq i))
      contMDiff_id (by norm_num : (3 / 4 : ℝ) < 1) hfid
  have hfdeep : ∀ p, p ∉ K.upTo (3 / 4) → f p = p := fun p hp =>
    K.glue_of_notMem_upTo hfper hfid hp
  have hfcases : ∀ p, (∃ i, ∃ z ∈ collarStrip, K.map i z = p) ∨ (p ∉ K.below 1 ∧ f p = p) := by
    intro p
    by_cases hp : p ∈ K.below 1
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
      exact Or.inl ⟨i, z, EndCollars.mem_strip le_rfl hz, rfl⟩
    · exact Or.inr ⟨hp, K.glue_of_notMem hp⟩
  have hbelow : ∀ i, ∀ z ∈ collarStrip, K.map i z ∈ K.below 1 := fun i z hz =>
    (K.mem_below_iff le_rfl hz).2 hz.2
  have hfneg : ∀ p, h (f p) < 0 := by
    intro p
    rcases hfcases p with ⟨i, z, hz, rfl⟩ | ⟨hp, he⟩
    · rw [hfmap i z hz, hmap i _ (pushC_mem (abs_re_lt hz)), pushC_re]
      exact levelFun_neg_iff.2 (eighth_lt_push hz.1.ne')
    · rw [he, hout p hp]
      norm_num
  have hfinj : Injective f := by
    intro p q he
    rcases hfcases p with ⟨i, z, hz, rfl⟩ | ⟨hp, hp'⟩ <;>
      rcases hfcases q with ⟨k, w, hw, rfl⟩ | ⟨hq, hq'⟩
    · rw [hfmap i z hz, hfmap k w hw] at he
      obtain ⟨hik, hre, him⟩ :=
        (K.eq_iff i k _ (pushC_mem (abs_re_lt hz)) _ (pushC_mem (abs_re_lt hw))).1 he
      rw [pushC_re, pushC_re] at hre
      refine (K.eq_iff i k z hz w hw).2 ⟨hik, ?_, by simpa using him⟩
      exact push_strictMonoOn.injOn (mem_Ici.2 hz.1.le) (mem_Ici.2 hw.1.le) hre
    · rw [hfmap i z hz, hq'] at he
      exact absurd (he ▸ hbelow i _ (pushC_mem (abs_re_lt hz))) hq
    · rw [hfmap k w hw, hp'] at he
      exact absurd (he ▸ hbelow k _ (pushC_mem (abs_re_lt hw))) hp
    · rwa [hp', hq'] at he
  have hfrange : ∀ q, h q < 0 → q ∈ range f := by
    intro q hq
    rcases hfcases q with ⟨i, z, hz, rfl⟩ | ⟨hp, he⟩
    · rw [hmap i z hz, levelFun_neg_iff] at hq
      obtain ⟨s, hs, hse⟩ := exists_push_eq ⟨hq, hz.2⟩
      have hw : (s : ℂ) + (z.im : ℂ) * Complex.I ∈ collarStrip := by simpa [collarStrip] using hs
      refine ⟨K.map i ((s : ℂ) + (z.im : ℂ) * Complex.I), ?_⟩
      rw [hfmap i _ hw]
      congr 1
      apply Complex.ext <;> simp [hse]
    · exact ⟨q, he⟩
  have hfdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ).det := by
    intro p
    by_cases hp : p ∈ K.upTo (3 / 4)
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
      have hz1 : z ∈ collarStrip := ⟨hz.1, by linarith [hz.2]⟩
      have hK : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (K.map i) z :=
        ((K.contMDiffOn i).contMDiffAt (hstrip.mem_nhds hz1)).mdifferentiableAt (by simp)
      have h1 := FloerAnalysis.det_mfderiv_comp (f := K.map i) (g := f) (x := z)
        ((hfs _).mdifferentiableAt (by simp)) hK
      have hev : f ∘ K.map i =ᶠ[𝓝 z] K.map i ∘ pushC :=
        eventually_of_mem (hstrip.mem_nhds hz1) fun w hw => hfmap i w hw
      have h2 := FloerAnalysis.det_mfderiv_comp (f := pushC) (g := K.map i) (x := z)
        (((K.contMDiffOn i).contMDiffAt (hstrip.mem_nhds
          (pushC_mem (abs_re_lt hz1)))).mdifferentiableAt (by simp))
        (contDiff_pushC.differentiable (by simp) z).mdifferentiableAt
      rw [mfderiv_eq_fderiv] at h2
      obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_push hz1.1
      have h3 : 0 < (fderiv ℝ pushC z).det := by rw [det_fderiv_pushC, hd'.deriv]; exact hd
      rw [hev.mfderiv_eq] at h1
      have h4 := mul_pos (K.det_pos i _ (pushC_mem (abs_re_lt hz1))) h3
      exact pos_of_mul_pos_left ((h1.symm.trans h2) ▸ h4) (K.det_pos i z hz1).le
    · have hev : f =ᶠ[𝓝 p] id :=
        eventually_of_mem ((K.isClosed_upTo (by norm_num)).isOpen_compl.mem_nhds hp) hfdeep
      rw [hev.mfderiv_eq, mfderiv_id]
      exact lt_of_lt_of_eq one_pos LinearMap.det_id.symm
  -- the embedding
  let jv : S → S × ℝ := fun p => (f p, √(0 - h (f p)))
  let j : S → CapOff.Double h 0 := fun p => ⟨jv p, Real.sq_sqrt (by linarith [hfneg p])⟩
  have hjv : ∀ p, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ jv p := fun p => by
    refine (hfs p).prodMk ?_
    have hs : ContDiffAt ℝ ∞ (fun t : ℝ => √(0 - t)) (h (f p)) :=
      (contDiffAt_const.sub contDiffAt_id).sqrt (by simpa using (hfneg p).ne)
    exact ContMDiffAt.comp (g := fun t : ℝ => √(0 - t)) (f := h ∘ f) p hs.contMDiffAt
      (hh.comp hfs p)
  have hjs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j := fun p => hcrit j p (hjv p)
  have hjdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j p : ℂ →L[ℝ] ℂ).det := fun p =>
    hdet j p (hjv p) (hsign j p (hjv p)
      (mul_pos (Real.sqrt_pos.2 (by linarith [hfneg p])) (hfdet p)) _ (hCx _))
  have hjinj : Injective j := fun p q he =>
    hfinj (congrArg Prod.fst (congrArg Subtype.val he))
  have hjrange : ∀ y : CapOff.Double h 0, 0 < y.1.2 → y ∈ range j := by
    intro y hy
    obtain ⟨p, hp⟩ := hfrange y.1.1 (by nlinarith [y.2])
    refine ⟨p, Subtype.ext (Prod.ext hp ?_)⟩
    show √(0 - h (f p)) = y.1.2
    rw [hp, ← y.2, Real.sqrt_sq hy.le]
  have hjemb : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hjs.continuous hjinj fun U hU => ?_
    rcases isEmpty_or_nonempty S with hS | hS
    · rw [Set.eq_empty_of_isEmpty U, image_empty]
      exact isOpen_empty
    obtain ⟨e, he, hec, -, -⟩ := FloerAnalysis.exists_openPartialHomeomorph_of_det_pos hU
      hjs.contMDiffOn hjinj.injOn fun p _ => hjdet p
    have := e.isOpen_image_of_subset_source (he ▸ hU) subset_rfl
    rwa [he, hec] at this
  -- the exchange
  let τ : CapOff.Double h 0 → CapOff.Double h 0 := fun y =>
    ⟨(y.1.1, -y.1.2), by show (-y.1.2) ^ 2 = _; rw [neg_sq]; exact y.2⟩
  have hτs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ τ := fun y => by
    refine hcrit τ y ((contMDiffAt_fst.comp y (hval y)).prodMk ?_)
    exact contDiff_neg.contMDiff.contMDiffAt.comp y (contMDiffAt_snd.comp y (hval y))
  -- the bands
  let clamp : ℂ → ℂ := fun z => if |z.re| < 1 then z else 0
  have hclamp : ∀ z, |(clamp z).re| < 1 := fun z => by
    simp only [clamp]
    split_ifs with hz
    · exact hz
    · simp
  let band : ι → ℂ → CapOff.Double h 0 := fun i z =>
    ⟨(K.map i (pushC (clamp z)), sheet (clamp z).re), by
      show sheet (clamp z).re ^ 2 = 0 - h (K.map i (pushC (clamp z)))
      rw [sheet_sq, hmap i _ (pushC_mem (hclamp z)), pushC_re]⟩
  have hbandv : ∀ i z, |z.re| < 1 → (band i z).1 = (K.map i (pushC z), sheet z.re) :=
    fun i z hz => by simp [band, clamp, hz]
  have hopen : IsOpen {z : ℂ | |z.re| < 1} :=
    isOpen_lt Complex.continuous_re.abs continuous_const
  have hbandS : ∀ i z, |z.re| < 1 →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ (fun u => (band i u).1) z := by
    intro i z hz
    refine (((hpushS i).contMDiffAt (hopen.mem_nhds hz)).prodMk
      (contDiff_sheet.comp Complex.reCLM.contDiff).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    exact eventually_of_mem (hopen.mem_nhds hz) fun w hw => hbandv i w hw
  have hbanddet : ∀ i z, |z.re| < 1 →
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (band i) z : ℂ →L[ℝ] ℂ).det := by
    intro i z hz
    refine hdet (band i) z (hbandS i z hz) ?_
    have hoff : ∀ u : ℂ, |u.re| < 1 → u.re ≠ 0 → ∀ x, band i u ∈ (ch x).source →
        0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => (C x).coord (band i w).1) u : ℂ →L[ℝ] ℂ).det := by
      intro u hu hu0 x hx
      refine hsign (band i) u (hbandS i u hu) ?_ x hx
      have hev : (fun w => (band i w).1.1) =ᶠ[𝓝 u] K.map i ∘ pushC :=
        eventually_of_mem (hopen.mem_nhds hu) fun w hw => congrArg Prod.fst (hbandv i w hw)
      have h2 := FloerAnalysis.det_mfderiv_comp (f := pushC) (g := K.map i) (x := u)
        (((K.contMDiffOn i).contMDiffAt (hstrip.mem_nhds (pushC_mem hu))).mdifferentiableAt
          (by simp))
        (contDiff_pushC.differentiable (by simp) u).mdifferentiableAt
      rw [mfderiv_eq_fderiv] at h2
      have hsd : 0 < sheet u.re * (fderiv ℝ pushC u).det := by
        rw [det_fderiv_pushC]
        rcases lt_or_gt_of_ne hu0 with hneg | hpos
        · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_push (neg_pos.2 hneg)
          have h3 : HasDerivAt push (d * -1) u.re :=
            (hd'.comp u.re (hasDerivAt_neg u.re)).congr_of_eventuallyEq
              (Eventually.of_forall fun t => (push_neg t).symm)
          rw [h3.deriv]
          nlinarith [sheet_neg hneg]
        · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_push hpos
          rw [hd'.deriv]
          exact mul_pos (sheet_pos hpos) hd
      rw [hev.mfderiv_eq, show (band i u).1.2 = sheet u.re from congrArg Prod.snd (hbandv i u hu)]
      refine (h2 ▸ ?_ : 0 < sheet u.re *
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (K.map i ∘ pushC) u : ℂ →L[ℝ] ℂ).det)
      rw [mul_left_comm]
      exact mul_pos (K.det_pos i _ (pushC_mem hu)) hsd
    by_cases hz0 : z.re = 0
    swap
    · exact hoff z hz hz0 _ (hCx _)
    -- at the edge the Jacobian has an inverse and is a limit of positive ones
    set x := band i z
    set g : ℂ → ℂ := fun w => (C x).coord (band i w).1 with hg
    have hnear : ∀ᶠ w in 𝓝 z, band i w ∈ (ch x).source :=
      (hcrit (band i) z (hbandS i z hz)).continuousAt.eventually
        ((ch x).open_source.mem_nhds (hCx x))
    have hgs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ g w := by
      filter_upwards [hnear, hopen.mem_nhds hz] with w hw hw'
      exact contMDiffAt_iff_contDiffAt.1
        (((C x).contMDiffOn_coord.contMDiffAt ((C x).isOpen_dom.mem_nhds hw)).comp w
          (hbandS i w hw'))
    have hgd : DifferentiableAt ℝ g z := hgs.self_of_nhds.differentiableAt (by simp)
    rw [mfderiv_eq_fderiv]
    refine lt_of_le_of_ne ?_ (Ne.symm ?_)
    · have hcont : ContinuousAt (fun w => (fderiv ℝ g w).det) z :=
        ContinuousLinearMap.continuous_det.continuousAt.comp
          (hgs.self_of_nhds.continuousAt_fderiv (by simp))
      by_contra! hlt
      have hfr : ∃ᶠ w in 𝓝 z, w.re ≠ 0 := by
        rw [frequently_iff]
        intro U hU
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hU
        refine ⟨z + ((δ / 2 : ℝ) : ℂ), hsub ?_, by simp [hz0, hδ.ne']⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      obtain ⟨w, hw0, hwlt, hw1, hw2⟩ := (hfr.and_eventually
        ((hcont.eventually_lt_const hlt).and
          ((show ∀ᶠ w : ℂ in 𝓝 z, |w.re| < 1 from hopen.mem_nhds hz).and hnear))).exists
      have h5 := hoff w hw1 hw0 x hw2
      rw [mfderiv_eq_fderiv] at h5
      exact absurd h5 (not_lt.2 hwlt.le)
    · obtain ⟨e, hze, -, hec, hes, -⟩ := K.exists_chart i (pushC_mem hz)
      set P := (C x).param
      let L : ℂ → ℂ := fun u => ((P u).2 : ℂ) + ((e.symm (P u).1).im : ℂ) * Complex.I
      have hPg : ∀ᶠ w in 𝓝 z, P (g w) = (band i w).1 := hnear.mono fun w hw =>
        (C x).param_coord _ hw (band i w).2
      have hze' : (P (g z)).1 = e (pushC z) := by
        rw [hPg.self_of_nhds, hbandv i z hz, hec]
      have hLd : DifferentiableAt ℝ L (g z) := by
        have hP := (C x).contMDiffOn_param.contMDiffAt
          ((C x).isOpen_range.mem_nhds ((ch x).map_source hnear.self_of_nhds))
        have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u => e.symm (P u).1) (g z) := by
          refine ContMDiffAt.comp (g := e.symm) (g z) ?_ (contMDiffAt_fst.comp (g z) hP)
          rw [hze']
          exact hes.contMDiffAt (e.open_target.mem_nhds (e.map_source hze))
        have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun u => (P u).2) (g z) :=
          contMDiffAt_snd.comp (g z) hP
        exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp _
          (contMDiffAt_iff_contDiffAt.1 h2))).add ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
          (Complex.imCLM.contDiff.contDiffAt.comp _ (contMDiffAt_iff_contDiffAt.1 h1))).mul
            contDiffAt_const)).differentiableAt (by simp)
      have hev : L ∘ g =ᶠ[𝓝 z] id := by
        filter_upwards [hPg, hopen.mem_nhds hz,
          contDiff_pushC.continuous.continuousAt.eventually (e.open_source.mem_nhds hze),
          (Complex.continuous_re.pow 2).continuousAt.eventually_lt_const
            (show z.re ^ 2 < 1 / 16 by rw [hz0]; norm_num)] with w hw hw1 hwe hws
        show ((P (g w)).2 : ℂ) + ((e.symm (P (g w)).1).im : ℂ) * Complex.I = w
        rw [hw, hbandv i w hw1, sheet_small hws.le]
        show (w.re : ℂ) + ((e.symm (K.map i (pushC w))).im : ℂ) * Complex.I = w
        rw [← hec, e.left_inv hwe, pushC_im, Complex.re_add_im]
      intro h0
      have h1 := fderiv_comp z hLd hgd
      rw [hev.fderiv_eq, fderiv_id] at h1
      have h2 := congrArg ContinuousLinearMap.det h1
      rw [CapOff.det_comp] at h2
      exact one_ne_zero ((LinearMap.det_id).symm.trans (h2.trans (mul_eq_zero_of_right _ h0)))
  refine ⟨CapOff.Double h 0, inferInstance, cs, hR, hYc, j, τ, band, hjemb, hjs, hjdet,
    fun y => Subtype.ext (Prod.ext rfl (neg_neg _)), hτs, ?_, fun i z hz =>
      (hcrit (band i) z (hbandS i z hz)).contMDiffWithinAt, hbanddet, ?_, ?_, ?_, ?_⟩
  · intro i z hz
    refine Subtype.ext ?_
    show (band i z).1 = (f (K.map i z), √(0 - h (f (K.map i z))))
    rw [hbandv i z (abs_re_lt hz), hfmap i z hz, hmap i _ (pushC_mem (abs_re_lt hz)), pushC_re]
    simp [sheet, hz.1.le]
  · intro i z hz
    have hz' : |(-(starRingEnd ℂ) z).re| < 1 := by simpa using hz
    refine Subtype.ext ?_
    show ((band i z).1.1, -(band i z).1.2) = _
    rw [hbandv i z hz, hbandv i _ hz']
    refine Prod.ext (congrArg (K.map i) ?_) (by simp [sheet_odd])
    apply Complex.ext <;> simp [push_neg]
  · intro i k z w hz hw
    constructor
    · intro he
      have he' : (band i z).1 = (band k w).1 := congrArg Subtype.val he
      rw [hbandv i z hz, hbandv k w hw] at he'
      obtain ⟨hik, hre, him⟩ :=
        (K.eq_iff i k _ (pushC_mem hz) _ (pushC_mem hw)).1 (congrArg Prod.fst he')
      have hσ : sheet z.re = sheet w.re := congrArg Prod.snd he'
      rw [pushC_re, pushC_re] at hre
      refine ⟨hik, ?_, by simpa using him⟩
      have h0 : sheet 0 = 0 := sheet_small (by norm_num)
      rcases lt_trichotomy z.re 0 with hn | hn | hn <;>
        rcases lt_trichotomy w.re 0 with hm | hm | hm
      · exact neg_injective (push_strictMonoOn.injOn (mem_Ici.2 (by linarith))
          (mem_Ici.2 (by linarith)) (by rw [push_neg, push_neg, hre]))
      · linarith [sheet_neg hn, (hm ▸ hσ : sheet z.re = sheet 0), h0]
      · linarith [sheet_neg hn, sheet_pos hm]
      · linarith [sheet_neg hm, (hn ▸ hσ : sheet 0 = sheet w.re), h0]
      · rw [hn, hm]
      · linarith [sheet_pos hm, (hn ▸ hσ : sheet 0 = sheet w.re), h0]
      · linarith [sheet_neg hm, sheet_pos hn]
      · linarith [sheet_pos hn, (hm ▸ hσ : sheet z.re = sheet 0), h0]
      · exact push_strictMonoOn.injOn (mem_Ici.2 hn.le) (mem_Ici.2 hm.le) hre
    · rintro ⟨rfl, hre, him⟩
      refine Subtype.ext ?_
      rw [hbandv i z hz, hbandv i w hw, hre]
      refine Prod.ext ((K.eq_iff i i _ (pushC_mem hz) _ (pushC_mem hw)).2
        ⟨rfl, by simp [hre], by simpa using him⟩) rfl
  · rintro p ⟨q, hq⟩
    have h1 : √(0 - h (f q)) = -√(0 - h (f p)) := congrArg (fun y => y.1.2) hq
    linarith [Real.sqrt_nonneg (0 - h (f q)),
      Real.sqrt_pos.2 (by linarith [hfneg p] : 0 < 0 - h (f p))]
  · intro y
    rcases lt_trichotomy y.1.2 0 with ht | ht | ht
    · exact Or.inr (Or.inl (hjrange _ (show 0 < -y.1.2 by linarith)))
    · have hy0 : h y.1.1 = 0 := by
        have := y.2
        rw [ht] at this
        linarith [this]
      rcases hfcases y.1.1 with ⟨i, z, hz, he⟩ | ⟨hp, -⟩
      · refine Or.inr (Or.inr ⟨i, z.im, Subtype.ext ?_⟩)
        rw [← he, hmap i z hz, levelFun_eq_zero_iff] at hy0
        rw [hbandv i _ (by simp)]
        refine Prod.ext (Eq.trans (congrArg (K.map i) ?_) he) ?_
        · apply Complex.ext <;> simp [push_zero, hy0]
        · simp [sheet_small (s := 0) (by norm_num), ht]
      · rw [hout _ hp] at hy0
        norm_num at hy0
    · exact Or.inl (hjrange y ht)

end FarFloer.Sutured

end
