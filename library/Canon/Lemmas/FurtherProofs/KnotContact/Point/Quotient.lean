/-
Quotients of the coordinates of curves in the quadric.
-/
import Canon.Lemmas.Analysis.Complex.HalfPlaneReflection
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricZeros
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Quotients on the quadric

Along a curve of the half plane in the quadric `u v = 1 - Z ^ 2` whose boundary is real on some arcs
both `u` and `v` may vanish at a point of these arcs.  Their quotient is continuous there, of norm
one.  Inside the half plane the product has a zero only where `Z` is one or minus one, and if `Z`
and `-Z` take a value near one at most once in all, then there is at most one, and it is simple.

## Main definitions

* `KnotContact.IsHalfPlaneFun`: functions on the half plane with a limit at infinity.
* `KnotContact.slitDisc`: the disc about one without the real numbers up to one.

## Main results

* `KnotContact.IsHalfPlaneFun.eq_of_turn`: one turn, one zero.
* `KnotContact.IsHalfPlaneFun.injOn_near_one`: values near one are taken once.
* `KnotContact.exists_tendsto_div`: the quotient at the edge.
* `KnotContact.exists_quotient`: the quotient of the coordinates.
-/

open Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace KnotContact

/-- Off a segment the quotient of the differences with its ends is no negative number. -/
theorem sub_div_sub_mem_slitPlane {w a b : ℂ} (h : w ∉ segment ℝ a b) :
    (w - a) / (w - b) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h1
  have hb : w - b ≠ 0 := sub_ne_zero.2 fun e => h (e ▸ right_mem_segment ℝ a b)
  set q := (w - a) / (w - b) with hq
  have h2 : q = (q.re : ℝ) := Complex.ext rfl (by simpa using h1.2)
  have h3 : 0 < 1 - q.re := by linarith [h1.1]
  have h4 : w - a = q.re * (w - b) := by rw [← h2, hq, div_mul_cancel₀ _ hb]
  have h5 : (1 - q.re : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  refine h ⟨1 / (1 - q.re), -q.re / (1 - q.re), by positivity,
    div_nonneg (by linarith [h1.1]) h3.le, by field_simp; ring, ?_⟩
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  linear_combination -h4

/-- The turn about the two ends of a segment is the same for a curve that misses it. -/
theorem HasTurn.of_segment {f : ℝ → ℂ} {l a b : ℂ} {d : ℝ} (hf : Continuous f)
    (hbot : Tendsto f atBot (𝓝 l)) (htop : Tendsto f atTop (𝓝 l)) (h : ∀ s, f s ∉ segment ℝ a b)
    (hl : l ∉ segment ℝ a b) (hb : HasTurn (fun s => f s - b) d) :
    HasTurn (fun s => f s - a) d := by
  have hne : ∀ {w}, w ∉ segment ℝ a b → w - b ≠ 0 := fun hw =>
    sub_ne_zero.2 fun e => hw (e ▸ right_mem_segment ℝ a b)
  have h1 := hb.mul (hasTurn_zero (f := fun s => (f s - a) / (f s - b))
    ((hf.sub continuous_const).div (hf.sub continuous_const) fun s => hne (h s))
    (fun s => sub_div_sub_mem_slitPlane (h s)) (sub_div_sub_mem_slitPlane hl)
    ((hbot.sub_const a).div (hbot.sub_const b) (hne hl))
    ((htop.sub_const a).div (htop.sub_const b) (hne hl)))
  simpa only [mul_div_cancel₀ _ (hne (h _)), add_zero] using h1

/-- A continuous function on the closed half plane, holomorphic inside, that tends to `l`. -/
structure IsHalfPlaneFun (f : ℂ → ℂ) (l : ℂ) : Prop where
  continuousOn : ContinuousOn f upperHalf
  differentiableOn : DifferentiableOn ℂ f {z | 0 < z.im}
  tendsto : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l)

theorem ofReal_mem_upperHalf (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]

theorem mem_upperHalf_of_pos {z : ℂ} (h : 0 < z.im) : z ∈ upperHalf :=
  h.le

namespace IsHalfPlaneFun

variable {f : ℂ → ℂ} {l : ℂ} (h : IsHalfPlaneFun f l)
include h

theorem continuous_real : Continuous fun s : ℝ => f s :=
  h.continuousOn.comp_continuous Complex.continuous_ofReal ofReal_mem_upperHalf

theorem tendsto_atBot : Tendsto (fun s : ℝ => f s) atBot (𝓝 l) :=
  h.tendsto.comp (tendsto_ofReal_cocompact tendsto_abs_atBot_atTop)

theorem tendsto_atTop : Tendsto (fun s : ℝ => f s) atTop (𝓝 l) :=
  h.tendsto.comp (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop)

theorem exists_turn (hl : l ≠ 0) (h0 : ∀ s : ℝ, f s ≠ 0) : ∃ N : ℕ,
    HasTurn (fun s => f s) (2 * Real.pi * N) ∧ (N = 0 → ∀ z ∈ upperHalf, f z ≠ 0) :=
  exists_nat_hasTurn h.continuousOn h.differentiableOn h.tendsto hl h0

/-- A function without zeros makes no turn. -/
theorem turn_eq_zero (hl : l ≠ 0) (h0 : ∀ z ∈ upperHalf, f z ≠ 0) : HasTurn (fun s => f s) 0 := by
  have hi : IsHalfPlaneFun (fun z => (f z)⁻¹) l⁻¹ := ⟨h.continuousOn.inv₀ h0,
    h.differentiableOn.inv fun z hz => h0 z (mem_upperHalf_of_pos hz), h.tendsto.inv₀ hl⟩
  obtain ⟨N, hN, -⟩ := h.exists_turn hl fun s => h0 s (ofReal_mem_upperHalf s)
  obtain ⟨M, hM, -⟩ := hi.exists_turn (inv_ne_zero hl) fun s =>
    inv_ne_zero (h0 s (ofReal_mem_upperHalf s))
  have h1 := hN.mul hM
  simp only [mul_inv_cancel₀ (h0 _ (ofReal_mem_upperHalf _))] at h1
  have h2 := h1.eq (hasTurn_zero (f := fun _ => 1) continuous_const
    (fun _ => Complex.one_mem_slitPlane) Complex.one_mem_slitPlane tendsto_const_nhds
    tendsto_const_nhds)
  have hπ := Real.pi_pos
  have h3 : (N : ℝ) = 0 := by
    have := Nat.cast_nonneg (α := ℝ) N
    have := Nat.cast_nonneg (α := ℝ) M
    nlinarith
  simpa [h3] using hN

end IsHalfPlaneFun

theorem hasArg_div_conj {z : ℂ} {r : ℝ} (h : HasArg z r) : HasArg (z / conj z) (2 * r) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  refine ⟨1, one_pos, ?_⟩
  have h1 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_div_mul_left _ _ h1, ← Complex.exp_sub]
  push_cast
  rw [one_mul]
  congr 1
  ring

/-- **The factor of a zero** makes one turn. -/
theorem hasTurn_factor {a : ℂ} (ha : 0 < a.im) :
    HasTurn (fun s : ℝ => (s - a) / (s - conj a)) (2 * Real.pi) := by
  set t : ℝ → ℝ := fun s => (s - a.re) / a.im
  have ht : Continuous t := (continuous_id.sub continuous_const).div_const _
  have harg : ∀ s : ℝ, HasArg (s - a) (Real.arctan (t s) - Real.pi / 2) := fun s => by
    have h1 : 0 < √(1 + t s ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨a.im * √(1 + t s ^ 2), by positivity, ?_⟩
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, Real.sin_arctan, Real.cos_arctan]
    apply Complex.ext
    · simp [t]
      field_simp
    · simp
      field_simp
  refine ⟨fun s => 2 * (Real.arctan (t s) - Real.pi / 2),
    ((Real.continuous_arctan.comp ht).sub continuous_const).const_mul 2, fun s => ?_,
    2 * (-(Real.pi / 2) - Real.pi / 2), ?_, ?_⟩
  · have h1 := hasArg_div_conj (harg s)
    rwa [map_sub, Complex.conj_ofReal] at h1
  · refine (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp ?_).sub_const
      _).const_mul 2
    exact (tendsto_atBot_add_const_right _ _ tendsto_id).atBot_div_const ha
  · rw [show 2 * (-(Real.pi / 2) - Real.pi / 2) + 2 * Real.pi =
      2 * (Real.pi / 2 - Real.pi / 2) by ring]
    refine (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp ?_).sub_const
      _).const_mul 2
    exact (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const ha

theorem upperHalf_mem_nhds_of_pos {a : ℂ} (ha : 0 < a.im) : upperHalf ∈ 𝓝 a :=
  mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds ha)
    fun _ => mem_upperHalf_of_pos

theorem sub_conj_ne_zero {a z : ℂ} (ha : 0 < a.im) (hz : z ∈ upperHalf) : z - conj a ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h1
  linarith [show 0 ≤ z.im from hz]

namespace IsHalfPlaneFun

variable {f : ℂ → ℂ} {l a : ℂ} (h : IsHalfPlaneFun f l) (ha : 0 < a.im) (hfa : f a = 0)
include h ha hfa

/-- A zero is divided out. -/
theorem dslope_mul : IsHalfPlaneFun (fun z => dslope f a z * (z - conj a)) l := by
  have hfd : DifferentiableAt ℂ f a := h.differentiableOn.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds ha)
  refine ⟨((continuousOn_dslope (upperHalf_mem_nhds_of_pos ha)).2 ⟨h.continuousOn, hfd⟩).mul
    (by fun_prop),
    ((Complex.differentiableOn_dslope
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds ha)).2 h.differentiableOn).mul
        (by fun_prop), ?_⟩
  have h1 : Tendsto (fun z => 1 + (a - conj a) * (z - a)⁻¹) (cocompact ℂ) (𝓝 1) := by
    have h2 : Tendsto (fun z => (z - a)⁻¹) (cocompact ℂ) (𝓝 0) := by
      have h3 := (Homeomorph.subRight a).isClosedEmbedding.tendsto_cocompact
      rw [← Metric.cobounded_eq_cocompact] at h3 ⊢
      exact tendsto_inv₀_cobounded.comp h3
    simpa using (h2.const_mul (a - conj a)).const_add 1
  have h4 := h.tendsto.mul (h1.mono_left inf_le_left)
  rw [mul_one] at h4
  refine h4.congr' (mem_of_superset
    (mem_inf_of_left (isCompact_singleton (x := a)).compl_mem_cocompact) fun z hz => ?_)
  have h5 : z - a ≠ 0 := sub_ne_zero.2 hz
  show f z * (1 + (a - conj a) * (z - a)⁻¹) = dslope f a z * (z - conj a)
  rw [dslope_of_ne _ hz, slope_def_field, hfa]
  field_simp
  ring

omit h in
theorem dslope_mul_factor {z : ℂ} (hz : z ∈ upperHalf) :
    dslope f a z * (z - conj a) * ((z - a) / (z - conj a)) = f z := by
  have h1 := sub_smul_dslope f a z
  rw [hfa, sub_zero, smul_eq_mul] at h1
  have := sub_conj_ne_zero ha hz
  field_simp
  rw [mul_comm, h1]

/-- **One turn, one zero.** -/
theorem eq_of_turn (hl : l ≠ 0) (h0 : ∀ s : ℝ, f s ≠ 0) {N : ℕ}
    (hN : HasTurn (fun s => f s) (2 * Real.pi * N)) (h1 : N ≤ 1) :
    N = 1 ∧ ∀ b, 0 < b.im → f b = 0 → b = a := by
  have h2 : ∀ {z}, z ∈ upperHalf → _ := fun hz => dslope_mul_factor (f := f) ha hfa hz
  obtain ⟨M, hM, hM0⟩ := (h.dslope_mul ha hfa).exists_turn hl fun s h3 => h0 s (by
    rw [← h2 (ofReal_mem_upperHalf s), h3, zero_mul])
  have h3 := hM.mul (hasTurn_factor ha)
  simp only [h2 (ofReal_mem_upperHalf _)] at h3
  have h4 : ((M + 1 : ℕ) : ℝ) = N := by
    have := h3.eq hN
    push_cast
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h5 : M + 1 = N := by exact_mod_cast h4
  refine ⟨by omega, fun b hb hfb => ?_⟩
  by_contra hne
  have hb' := mem_upperHalf_of_pos hb
  have h6 := h2 hb'
  rw [hfb] at h6
  exact mul_ne_zero (hM0 (by omega) b hb') (div_ne_zero (sub_ne_zero.2 hne)
    (sub_conj_ne_zero ha hb')) h6

end IsHalfPlaneFun

/-- A function with one simple zero makes one turn. -/
theorem IsHalfPlaneFun.turn_eq_two_pi {f : ℂ → ℂ} {l a : ℂ} (h : IsHalfPlaneFun f l) (hl : l ≠ 0)
    (ha : 0 < a.im) (hfa : f a = 0) (hda : deriv f a ≠ 0) (h0 : ∀ z ∈ upperHalf, f z = 0 → z = a) :
    HasTurn (fun s => f s) (2 * Real.pi) := by
  have h2 : ∀ {z}, z ∈ upperHalf → _ := fun hz => dslope_mul_factor (f := f) ha hfa hz
  have h3 := ((h.dslope_mul ha hfa).turn_eq_zero hl fun z hz h4 => ?_).mul (hasTurn_factor ha)
  · simpa only [h2 (ofReal_mem_upperHalf _), zero_add] using h3
  · obtain rfl := h0 z hz (by rw [← h2 hz, h4, zero_mul])
    rw [dslope_same] at h4
    exact mul_ne_zero hda (sub_conj_ne_zero ha hz) h4

/-- The disc about one without the real numbers up to one. -/
def slitDisc (δ : ℝ) : Set ℂ :=
  {w | ‖w - 1‖ < δ ∧ (w.im = 0 → 1 < w.re)}

/-- It is star-shaped. -/
theorem segment_subset_slitDisc {δ : ℝ} {w : ℂ} (hw : w ∈ slitDisc δ) :
    segment ℝ w (1 + δ / 2 : ℝ) ⊆ slitDisc δ := by
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hw.1
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : a • w + b • ((1 + δ / 2 : ℝ) : ℂ) - 1 = a • (w - 1) + b • ((δ / 2 : ℝ) : ℂ) := by
    simp only [Complex.real_smul]
    push_cast
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    linear_combination this
  refine ⟨?_, fun h => ?_⟩
  · rw [h1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      Real.norm_of_nonneg (by positivity)]
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith
    · nlinarith [hw.1]
  · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, Complex.ofReal_im,
      mul_zero, add_zero, mul_eq_zero] at h
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith
    · nlinarith [mul_pos ha' (sub_pos.2 (hw.2 (h.resolve_left ha'.ne'))), mul_nonneg hb hδ.le]

/-- Near each value near one there are values in the slit disc. -/
theorem frequently_mem_slitDisc {δ : ℝ} {w : ℂ} (hw : ‖w - 1‖ < δ) :
    ∃ᶠ w' in 𝓝 w, w' ∈ slitDisc δ := by
  have h1 : Tendsto (fun η : ℝ => w + η * Complex.I) (𝓝[≠] 0) (𝓝 w) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine h1.frequently (Eventually.frequently ?_)
  have h2 : ∀ᶠ η : ℝ in 𝓝[≠] 0, w.im + η ≠ 0 := by
    by_cases h0 : w.im = 0
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simpa [h0] using hη
    · exact ((continuous_const.add continuous_id).tendsto' (0 : ℝ) w.im
        (by simp)).mono_left nhdsWithin_le_nhds |>.eventually_ne h0
  filter_upwards [h1.eventually ((isOpen_lt (by fun_prop : Continuous fun w : ℂ => ‖w - 1‖)
    continuous_const).mem_nhds hw), h2] with η h3 h4
  exact ⟨h3, fun h5 => absurd (by simpa using h5) h4⟩

/-- **Values near one.**  If the boundary values of a function stay away from one or are real
numbers up to one, and it takes some value of the slit disc at most once, then it takes each value
near one at most once inside. -/
theorem IsHalfPlaneFun.injOn_near_one {Z : ℂ → ℂ} {l c : ℂ} {δ : ℝ} (h : IsHalfPlaneFun Z l)
    (hb : ∀ s : ℝ, Z s ∉ slitDisc δ) (hl : δ ≤ ‖l - 1‖) (hc : c ∈ slitDisc δ) {N : ℕ}
    (hN : HasTurn (fun s => Z s - c) (2 * Real.pi * N)) (h1 : N ≤ 1) :
    (∀ z, 0 < z.im → ‖Z z - 1‖ < δ → N = 1) ∧ InjOn Z {z | 0 < z.im ∧ ‖Z z - 1‖ < δ} := by
  have hl' : l ∉ slitDisc δ := fun h2 => h2.1.not_ge hl
  have hseg : ∀ {w}, w ∈ slitDisc δ → ∀ {x}, x ∉ slitDisc δ → x ∉ segment ℝ w (1 + δ / 2 : ℝ) :=
    fun hw _ hx h2 => hx (segment_subset_slitDisc hw h2)
  have hmid : HasTurn (fun s => Z s - (1 + δ / 2 : ℝ)) (2 * Real.pi * N) := by
    refine .of_segment h.continuous_real h.tendsto_atBot h.tendsto_atTop (b := c) (fun s => ?_) ?_
      hN
    · rw [segment_symm]
      exact hseg hc (hb s)
    · rw [segment_symm]
      exact hseg hc hl'
  have hturn : ∀ w ∈ slitDisc δ, HasTurn (fun s => Z s - w) (2 * Real.pi * N) := fun w hw =>
    .of_segment h.continuous_real h.tendsto_atBot h.tendsto_atTop (fun s => hseg hw (hb s))
      (hseg hw hl') hmid
  have hone : ∀ w ∈ slitDisc δ, ∀ a, 0 < a.im → Z a = w → N = 1 ∧ ∀ b, 0 < b.im → Z b = w → b = a :=
    fun w hw a ha haw => by
      have h2 : IsHalfPlaneFun (fun z => Z z - w) (l - w) :=
        ⟨h.continuousOn.sub continuousOn_const, h.differentiableOn.sub_const w,
          h.tendsto.sub_const w⟩
      obtain ⟨h3, h4⟩ := h2.eq_of_turn ha (sub_eq_zero.2 haw) (sub_ne_zero.2 fun e => hl' (e ▸ hw))
        (fun s => sub_ne_zero.2 fun e => hb s (e ▸ hw)) (hturn w hw) h1
      exact ⟨h3, fun b hb hbw => h4 b hb (sub_eq_zero.2 hbw)⟩
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmap : ∀ a : ℂ, 0 < a.im → ‖Z a - 1‖ < δ → 𝓝 (Z a) ≤ map Z (𝓝 a) := fun a ha haδ => by
    refine (h.differentiableOn.analyticAt
      (hopen.mem_nhds ha)).eventually_constant_or_nhds_le_map_nhds.resolve_left fun h2 => ?_
    have h3 : EqOn Z (fun _ => Z a) {z | 0 < z.im} :=
      (h.differentiableOn.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_halfSpace_im_gt 0).isPreconnected ha h2
    have h4 : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) atTop (cocompact ℂ ⊓ 𝓟 upperHalf) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_abs_atTop_atTop
      · filter_upwards [eventually_ge_atTop 0] with s hs
        simpa [upperHalf] using hs
    have h5 : Tendsto (fun _ : ℝ => Z a) atTop (𝓝 l) := by
      refine (h.tendsto.comp h4).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      exact h3 (show 0 < ((s : ℂ) * Complex.I).im by simpa using hs)
    rw [tendsto_nhds_unique tendsto_const_nhds h5] at haδ
    exact haδ.not_ge hl
  constructor
  · intro a ha haδ
    obtain ⟨w, hw, b, hb, rfl⟩ := ((frequently_mem_slitDisc haδ).and_eventually
      (hmap a ha haδ (image_mem_map (hopen.mem_nhds ha)))).exists
    exact (hone _ hw b hb rfl).1
  · rintro a ⟨ha, haδ⟩ b ⟨hb, -⟩ hab
    by_contra hne
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne
    obtain ⟨w, hw, ⟨a', ha', hwa⟩, b', hb', hwb⟩ := ((frequently_mem_slitDisc haδ).and_eventually
      (inter_mem (hmap a ha haδ (image_mem_map ((hopen.inter hU).mem_nhds ⟨ha, haU⟩)))
        (hab ▸ hmap b hb (hab ▸ haδ)
          (image_mem_map ((hopen.inter hV).mem_nhds ⟨hb, hbV⟩))))).exists
    have h2 := (hone w hw a' ha'.1 hwa).2 b' hb'.1 hwb
    exact disjoint_left.1 hUV ha'.2 (h2 ▸ hb'.2)

section Extension

variable {u v : ℂ → ℂ} {p q : ℂ} {I : Set ℝ} (hu : IsHalfPlaneFun u p) (hv : IsHalfPlaneFun v q)
  (hI : IsOpen I) (hreal : ∀ s ∈ I, v s = conj (u s)) (hv0 : ∀ z, 0 < z.im → v z ≠ 0)
include hu hv hI hreal hv0

/-- **The quotient at the edge.**  Where two functions are conjugate on the edge their quotient has
a limit of norm one. -/
theorem exists_tendsto_div {s : ℝ} (hs : s ∈ I) : ∃ y : ℂ, ‖y‖ = 1 ∧
    Tendsto (fun z => u z / v z) (𝓝[{z | 0 < z.im}] (s : ℂ)) (𝓝 y) := by
  set U : Set ℂ := {z | z.re ∈ I} with hUd
  have hU : IsOpen U := hI.preimage Complex.continuous_re
  have hsymm : ∀ z ∈ U, conj z ∈ U := fun z hz => by simpa [hUd] using hz
  have hcu : ContinuousOn u (U ∩ {z | 0 ≤ z.im}) := hu.continuousOn.mono inter_subset_right
  have hcv : ContinuousOn v (U ∩ {z | 0 ≤ z.im}) := hv.continuousOn.mono inter_subset_right
  have hdu : DifferentiableOn ℂ u (U ∩ {z | 0 < z.im}) :=
    hu.differentiableOn.mono inter_subset_right
  have hdv : DifferentiableOn ℂ v (U ∩ {z | 0 < z.im}) :=
    hv.differentiableOn.mono inter_subset_right
  have hedge : ∀ z ∈ U, z.im = 0 → v z = conj (u z) := fun z hz h => by
    have h1 := hreal z.re hz
    rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simpa using h.symm)] at h1
  obtain ⟨A, hA, hAe, hAc⟩ := Complex.exists_differentiableOn_eqOn_conj_symm
    (f := fun z => (u z + v z) / 2) hU hsymm ((hcu.add hcv).div_const 2) ((hdu.add hdv).div_const 2)
    fun z hz h => by simp [hedge z hz h]
  obtain ⟨B, hB, hBe, hBc⟩ := Complex.exists_differentiableOn_eqOn_conj_symm
    (f := fun z => (v z - u z) * Complex.I / 2) hU hsymm
    (((hcv.sub hcu).mul_const Complex.I).div_const 2)
    (((hdv.sub hdu).mul_const Complex.I).div_const 2) fun z hz h => by simp [hedge z hz h]
  set w : ℂ → ℂ := fun z => A z - Complex.I * B z with hw
  have hwv : ∀ z ∈ U, 0 ≤ z.im → w z = v z := fun z hz h => by
    simp only [hw, hAe ⟨hz, h⟩, hBe ⟨hz, h⟩]
    linear_combination (-(v z - u z) / 2) * Complex.I_mul_I
  have hwu : ∀ z ∈ U, 0 ≤ z.im → conj (w (conj z)) = u z := fun z hz h => by
    simp only [hw, hAc z hz, hBc z hz, map_sub, map_mul, Complex.conj_conj, Complex.conj_I,
      hAe ⟨hz, h⟩, hBe ⟨hz, h⟩]
    linear_combination ((v z - u z) / 2) * Complex.I_mul_I
  have hsU : (s : ℂ) ∈ U := by simpa [hUd] using hs
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcl : (s : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hne := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hnear : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (s : ℂ), z ∈ U ∧ 0 < z.im :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hsU)) self_mem_nhdsWithin
  have hwa : AnalyticAt ℂ w s :=
    (hA.sub (hB.const_mul Complex.I)).analyticAt (hU.mem_nhds hsU)
  obtain ⟨n, g, hg, hg0, hgw⟩ := hwa.exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h => by
    obtain ⟨z, h1, h2, h3⟩ := ((h.filter_mono nhdsWithin_le_nhds).and hnear).exists
    exact hv0 z h3 (hwv z h2 h3.le ▸ h1)
  have hconj : Tendsto (fun z : ℂ => conj z) (𝓝 (s : ℂ)) (𝓝 s) := by
    simpa using Complex.continuous_conj.tendsto (s : ℂ)
  refine ⟨conj (g s) / g s, by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hg0)], ?_⟩
  have h1 : Tendsto (fun z => conj (g (conj z)) / g z) (𝓝 (s : ℂ)) (𝓝 (conj (g s) / g s)) :=
    ((Complex.continuous_conj.tendsto _).comp (hg.continuousAt.tendsto.comp hconj)).div
      hg.continuousAt.tendsto hg0
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hnear, (hgw.and (hconj.eventually hgw)).filter_mono nhdsWithin_le_nhds]
    with z ⟨hzU, hz⟩ ⟨h2, h3⟩
  have h4 : z - s ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  rw [← hwu z hzU hz.le, ← hwv z hzU hz.le, h2, h3, smul_eq_mul, smul_eq_mul, map_mul, map_pow,
    map_sub, Complex.conj_conj, Complex.conj_ofReal, mul_div_mul_left _ _ (pow_ne_zero n h4)]

/-- **The quotient** of two functions that are conjugate on a part of the edge and have no zeros on
the other one. -/
theorem exists_quotient_of_ne_zero (hq : q ≠ 0) (hoff : ∀ s : ℝ, s ∉ I → u s ≠ 0 ∧ v s ≠ 0) :
    ∃ g : ℂ → ℂ, IsHalfPlaneFun g (p / q) ∧ (∀ s : ℝ, g s ≠ 0) ∧ (∀ s ∈ I, ‖g s‖ = 1) ∧
      ∀ z ∈ upperHalf, g z * v z = u z := by
  set O : Set ℂ := {z | 0 < z.im} with hO
  have hopen : IsOpen O := isOpen_lt continuous_const Complex.continuous_im
  have hcl : upperHalf ⊆ closure O := by
    rw [Complex.closure_setOfPred_lt_im]
    exact subset_rfl
  have hsub : O ⊆ upperHalf := fun z => mem_upperHalf_of_pos
  have hcu : ∀ x ∈ upperHalf, Tendsto u (𝓝[O] x) (𝓝 (u x)) := fun x hx =>
    (hu.continuousOn x hx).mono_left (nhdsWithin_mono x hsub)
  have hcv : ∀ x ∈ upperHalf, Tendsto v (𝓝[O] x) (𝓝 (v x)) := fun x hx =>
    (hv.continuousOn x hx).mono_left (nhdsWithin_mono x hsub)
  have hlim : ∀ x ∈ upperHalf, ∃ y, Tendsto (fun z => u z / v z) (𝓝[O] x) (𝓝 y) ∧
      ((∃ s ∈ I, x = s) → ‖y‖ = 1) := fun x hx => by
    by_cases hI' : ∃ s ∈ I, x = s
    · obtain ⟨s, hs, rfl⟩ := hI'
      obtain ⟨y, h1, h2⟩ := exists_tendsto_div hu hv hI hreal hv0 hs
      exact ⟨y, h2, fun _ => h1⟩
    · refine ⟨u x / v x, (hcu x hx).div (hcv x hx) ?_, fun h => absurd h hI'⟩
      rcases (show 0 ≤ x.im from hx).eq_or_lt with h | h
      · have h1 : ((x.re : ℝ) : ℂ) = x := Complex.ext rfl (by simpa using h)
        exact h1 ▸ (hoff x.re fun h2 => hI' ⟨x.re, h2, h1.symm⟩).2
      · exact hv0 x h
  set g := extendFrom O fun z => u z / v z with hg
  have hgy : ∀ x ∈ upperHalf, ∀ y, Tendsto (fun z => u z / v z) (𝓝[O] x) (𝓝 y) → g x = y :=
    fun x hx y h => extendFrom_eq (hcl hx) h
  have hgv : ∀ z ∈ upperHalf, g z * v z = u z := fun x hx => by
    have := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx)
    obtain ⟨y, hy, -⟩ := hlim x hx
    rw [hgy x hx y hy]
    refine tendsto_nhds_unique (hy.mul (hcv x hx)) ((hcu x hx).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [div_mul_cancel₀ _ (hv0 z hz)]
  have hnorm : ∀ s ∈ I, ‖g s‖ = 1 := fun s hs => by
    obtain ⟨y, hy, h1⟩ := hlim s (ofReal_mem_upperHalf s)
    rw [hgy _ (ofReal_mem_upperHalf s) y hy]
    exact h1 ⟨s, hs, rfl⟩
  refine ⟨g, ⟨continuousOn_extendFrom hcl fun x hx => (hlim x hx).imp fun _ h => h.1, ?_, ?_⟩,
    fun s => ?_, hnorm, hgv⟩
  · refine (hu.differentiableOn.div hv.differentiableOn fun z hz => hv0 z hz).congr fun z hz => ?_
    rw [Pi.div_apply, eq_div_iff (hv0 z hz), hgv z (hsub hz)]
  · refine (hu.tendsto.div hv.tendsto hq).congr' ?_
    filter_upwards [hv.tendsto.eventually_ne hq, mem_inf_of_right (mem_principal_self _)]
      with z h1 h2
    rw [Pi.div_apply, ← hgv z h2, mul_div_cancel_right₀ _ h1]
  · by_cases hs : s ∈ I
    · exact norm_ne_zero_iff.1 (by rw [hnorm s hs]; exact one_ne_zero)
    · intro h
      exact (hoff s hs).1 (by rw [← hgv s (ofReal_mem_upperHalf s), h, zero_mul])

/-- If the product has one simple zero inside, and it is one of the first function, then the
quotient makes one turn. -/
theorem exists_quotient_of_simple_zero (hp : p ≠ 0) (hq : q ≠ 0)
    (hoff : ∀ s : ℝ, s ∉ I → u s ≠ 0 ∧ v s ≠ 0) {a : ℂ} (ha : 0 < a.im) (hua : u a = 0)
    (hder : deriv (fun z => u z * v z) a ≠ 0) (huniq : ∀ b, 0 < b.im → u b = 0 → b = a) :
    ∃ g : ℂ → ℂ, IsHalfPlaneFun g (p / q) ∧ (∀ s : ℝ, g s ≠ 0) ∧ (∀ s ∈ I, ‖g s‖ = 1) ∧
      (∀ z ∈ upperHalf, g z * v z = u z) ∧ HasTurn (fun s => g s) (2 * Real.pi) := by
  obtain ⟨g, hg, hg0, hg1, hgv⟩ := exists_quotient_of_ne_zero hu hv hI hreal hv0 hq hoff
  have ha' := mem_upperHalf_of_pos ha
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hga : g a = 0 := (mul_eq_zero.1 ((hgv a ha').trans hua)).resolve_right (hv0 a ha)
  refine ⟨g, hg, hg0, hg1, hgv, hg.turn_eq_two_pi (div_ne_zero hp hq) ha hga (fun h => hder ?_)
    fun z hz h => ?_⟩
  · have h1 : (fun z => u z * v z) =ᶠ[𝓝 a] fun z => g z * v z ^ 2 := by
      filter_upwards [hopen.mem_nhds ha] with z hz
      rw [← hgv z (mem_upperHalf_of_pos hz)]
      ring
    rw [h1.deriv_eq, ((hg.differentiableOn.differentiableAt (hopen.mem_nhds ha)).hasDerivAt.fun_mul
      ((hv.differentiableOn.differentiableAt (hopen.mem_nhds ha)).hasDerivAt.fun_pow 2)).deriv, h,
      hga]
    ring
  · rcases (show 0 ≤ z.im from hz).eq_or_lt with h1 | h1
    · have h2 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h1)
      exact absurd (h2 ▸ h) (hg0 z.re)
    · exact huniq z h1 (by rw [← hgv z hz, h, zero_mul])

end Extension

/-- **Zeros of the coordinates.**  On the quadric `u v = 1 - Z ^ 2` the product of the coordinates
has a zero inside only if `Z` or `-Z` takes the value `c` near one, and then it is simple and the
only one. -/
theorem zeros_of_turn {u v Z : ℂ → ℂ} {l c : ℂ} {δ : ℝ} {N N' : ℕ} (hZ : IsHalfPlaneFun Z l)
    (h : ∀ z ∈ upperHalf, u z * v z = 1 - Z z ^ 2)
    (hb : ∀ s : ℝ, Z s ∉ slitDisc δ ∧ -Z s ∉ slitDisc δ) (hl : δ ≤ ‖l - 1‖ ∧ δ ≤ ‖l + 1‖)
    (hc : c ∈ slitDisc δ) (hN : HasTurn (fun s => Z s - c) (2 * Real.pi * N))
    (hN' : HasTurn (fun s => -Z s - c) (2 * Real.pi * N')) (h1 : N + N' ≤ 1) {a : ℂ} (ha : 0 < a.im)
    (ha0 : u a * v a = 0) : N + N' = 1 ∧ deriv (fun z => u z * v z) a ≠ 0 ∧
      ∀ b, 0 < b.im → u b * v b = 0 → b = a := by
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hc.1
  obtain ⟨h2, h3⟩ := hZ.injOn_near_one (fun s => (hb s).1) hl.1 hc hN (by omega)
  have hZ' : IsHalfPlaneFun (fun z => -Z z) (-l) :=
    ⟨hZ.continuousOn.neg, hZ.differentiableOn.neg, hZ.tendsto.neg⟩
  obtain ⟨h4, h5⟩ := hZ'.injOn_near_one (fun s => (hb s).2)
    (by rw [← norm_neg]; simpa [add_comm] using hl.2) hc hN' (by omega)
  have hval : ∀ b, 0 < b.im → u b * v b = 0 → Z b = 1 ∨ -Z b = 1 := fun b hb hb0 => by
    have h6 : (Z b - 1) * (-Z b - 1) = 0 := by
      linear_combination hb0 - h b (mem_upperHalf_of_pos hb)
    exact (mul_eq_zero.1 h6).imp sub_eq_zero.1 sub_eq_zero.1
  have hmem : ∀ {W : ℂ → ℂ} {b : ℂ}, 0 < b.im → W b = 1 → b ∈ {z | 0 < z.im ∧ ‖W z - 1‖ < δ} :=
    fun hb hW => ⟨hb, by rwa [hW, sub_self, norm_zero]⟩
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hder : ∀ {W : ℂ → ℂ}, DifferentiableOn ℂ W {z | 0 < z.im} →
      InjOn W {z | 0 < z.im ∧ ‖W z - 1‖ < δ} → W a = 1 → deriv W a ≠ 0 := fun hW hinj h6 =>
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn (hW.continuousOn.isOpen_inter_preimage hopen
      (isOpen_lt (by fun_prop : Continuous fun w : ℂ => ‖w - 1‖) continuous_const))
      (hW.mono fun _ hz => hz.1) hinj (hmem ha h6)
  have hZa : Z a ≠ 0 ∧ deriv Z a ≠ 0 ∧ N + N' = 1 ∧ ∀ b, 0 < b.im → u b * v b = 0 → b = a := by
    rcases hval a ha ha0 with h6 | h6
    · have h7 := h2 a ha (hmem ha h6).2
      refine ⟨by simp [h6], hder hZ.differentiableOn h3 h6, by omega, fun b hb hb0 => ?_⟩
      refine (hval b hb hb0).elim (fun h8 => h3 (hmem hb h8) (hmem ha h6) (h8.trans h6.symm))
        fun h8 => ?_
      have := h4 b hb (hmem (W := fun z => -Z z) hb h8).2
      omega
    · have h7 := h4 a ha (hmem (W := fun z => -Z z) ha h6).2
      refine ⟨fun h8 => by simp [h8] at h6, fun h8 => hder hZ'.differentiableOn h5 h6 (by
        rw [deriv.fun_neg, h8, neg_zero]), by omega, fun b hb hb0 => ?_⟩
      refine (hval b hb hb0).elim (fun h8 => ?_) fun h8 =>
        h5 (hmem (W := fun z => -Z z) hb h8) (hmem (W := fun z => -Z z) ha h6) (h8.trans h6.symm)
      have := h2 b hb (hmem hb h8).2
      omega
  refine ⟨hZa.2.2.1, ?_, hZa.2.2.2⟩
  have h6 : (fun z => u z * v z) =ᶠ[𝓝 a] fun z => 1 - Z z ^ 2 := by
    filter_upwards [hopen.mem_nhds ha] with z hz
    exact h z (mem_upperHalf_of_pos hz)
  rw [h6.deriv_eq, ((((hZ.differentiableOn.differentiableAt
    (hopen.mem_nhds ha)).hasDerivAt).fun_pow 2).const_sub 1).deriv]
  simpa using ⟨hZa.1, hZa.2.1⟩

/-- **Quotients on the quadric.**  Let a holomorphic curve `(u, v, Z)` of the half plane in the
quadric `u v = 1 - Z ^ 2` have real points on the open part `I` of the boundary, and let `Z` stay
off `1` and `-1` on the rest of it.  If `Z` and `-Z` take a value `c` near `1` at most once in all,
then `u / v` or `v / u` is a continuous function without zeros on the boundary, with at most as many
zeros inside. -/
theorem exists_quotient {u v Z : ℂ → ℂ} {p q l c : ℂ} {I : Set ℝ} {δ : ℝ}
    (hc : ContinuousOn u upperHalf ∧ ContinuousOn v upperHalf ∧ ContinuousOn Z upperHalf)
    (hd : DifferentiableOn ℂ u {z | 0 < z.im} ∧ DifferentiableOn ℂ v {z | 0 < z.im} ∧
      DifferentiableOn ℂ Z {z | 0 < z.im})
    (hlim : Tendsto u (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 p) ∧
      Tendsto v (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 q) ∧ Tendsto Z (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 l))
    (h : ∀ z ∈ upperHalf, u z * v z = 1 - Z z ^ 2)
    (hI : IsOpen I) (hreal : ∀ s ∈ I, v s = conj (u s) ∧ (Z s).im = 0)
    (hδ : ∀ s : ℝ, s ∉ I → δ ≤ ‖Z s - 1‖ ∧ δ ≤ ‖Z s + 1‖) (hl : δ ≤ ‖l - 1‖ ∧ δ ≤ ‖l + 1‖)
    (hcδ : ‖c - 1‖ < δ) (hc1 : c.im = 0 → 1 < c.re) {N N' : ℕ}
    (hN : HasTurn (fun s => Z s - c) (2 * Real.pi * N))
    (hN' : HasTurn (fun s => -Z s - c) (2 * Real.pi * N')) (h1 : N + N' ≤ 1) :
    ∃ (g : ℂ → ℂ) (M : ℕ), M ≤ N + N' ∧ ContinuousOn g upperHalf ∧
      DifferentiableOn ℂ g {z | 0 < z.im} ∧ (∀ s : ℝ, g s ≠ 0) ∧ (∀ s ∈ I, ‖g s‖ = 1) ∧
      HasTurn (fun s => g s) (2 * Real.pi * M) ∧
      ((∀ z ∈ upperHalf, g z * v z = u z) ∨ ∀ z ∈ upperHalf, g z * u z = v z) := by
  have hδ0 : 0 < δ := (norm_nonneg _).trans_lt hcδ
  have hu : IsHalfPlaneFun u p := ⟨hc.1, hd.1, hlim.1⟩
  have hv : IsHalfPlaneFun v q := ⟨hc.2.1, hd.2.1, hlim.2.1⟩
  have hZ : IsHalfPlaneFun Z l := ⟨hc.2.2, hd.2.2, hlim.2.2⟩
  have hsq : ∀ {x : ℂ}, δ ≤ ‖x - 1‖ ∧ δ ≤ ‖x + 1‖ → 1 - x ^ 2 ≠ 0 := fun {x} hx h2 => by
    have h3 : (x - 1) * (x + 1) = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · rw [h4, norm_zero] at hx
      exact hδ0.not_ge hx.1
    · rw [h4, norm_zero] at hx
      exact hδ0.not_ge hx.2
  have hpq : p * q ≠ 0 := by
    have h2 := (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop).neBot
    rw [tendsto_nhds_unique (hlim.1.mul hlim.2.1) (((hlim.2.2.pow 2).const_sub 1).congr'
      (mem_of_superset (mem_inf_of_right (mem_principal_self _)) fun z hz => (h z hz).symm))]
    exact hsq hl
  obtain ⟨hp, hq⟩ := mul_ne_zero_iff.1 hpq
  have hoff : ∀ s : ℝ, s ∉ I → u s ≠ 0 ∧ v s ≠ 0 := fun s hs =>
    mul_ne_zero_iff.1 (by rw [h s (ofReal_mem_upperHalf s)]; exact hsq (hδ s hs))
  have hb : ∀ s : ℝ, Z s ∉ slitDisc δ ∧ -Z s ∉ slitDisc δ := fun s => by
    by_cases hs : s ∈ I
    · obtain ⟨h2, h3⟩ := hreal s hs
      have h4 := congrArg Complex.re (h s (ofReal_mem_upperHalf s))
      rw [h2, Complex.mul_conj, Complex.ofReal_re, Complex.sub_re, pow_two, Complex.mul_re, h3,
        Complex.one_re] at h4
      have h5 := Complex.normSq_nonneg (u s)
      exact ⟨fun h6 => by nlinarith [h6.2 h3], fun h6 => by
        have := h6.2 (by simpa using h3)
        rw [Complex.neg_re] at this
        nlinarith⟩
    · refine ⟨fun h2 => h2.1.not_ge (hδ s hs).1, fun h2 => h2.1.not_ge ?_⟩
      rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
      exact (hδ s hs).2
  have hzeros := fun a ha => zeros_of_turn (a := a) hZ h hb hl ⟨hcδ, hc1⟩ hN hN' h1 ha
  by_cases h2 : ∃ a : ℂ, 0 < a.im ∧ u a * v a = 0
  · obtain ⟨a, ha, ha0⟩ := h2
    obtain ⟨h3, h4, h5⟩ := hzeros a ha ha0
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h6 : u a = 0 → v a ≠ 0 := fun hua hva => h4 (by
      rw [((hu.differentiableOn.differentiableAt (hopen.mem_nhds ha)).hasDerivAt.fun_mul
        (hv.differentiableOn.differentiableAt (hopen.mem_nhds ha)).hasDerivAt).deriv, hua, hva]
      ring)
    rcases mul_eq_zero.1 ha0 with hua | hva
    · obtain ⟨g, hg, hg0, hg1, hgv, hgt⟩ := exists_quotient_of_simple_zero hu hv hI
        (fun s hs => (hreal s hs).1)
        (fun z hz hvz => h6 hua (h5 z hz (by rw [hvz, mul_zero]) ▸ hvz))
        hp hq hoff ha hua h4 fun b hb hub => h5 b hb (by rw [hub, zero_mul])
      exact ⟨g, 1, h3.ge, hg.continuousOn, hg.differentiableOn, hg0, hg1, by simpa using hgt,
        .inl hgv⟩
    · obtain ⟨g, hg, hg0, hg1, hgv, hgt⟩ := exists_quotient_of_simple_zero hv hu hI
        (fun s hs => by rw [(hreal s hs).1, Complex.conj_conj])
        (fun z hz huz => h6 (h5 z hz (by rw [huz, zero_mul]) ▸ huz) hva)
        hq hp (fun s hs => (hoff s hs).symm) ha hva (by simpa only [mul_comm] using h4)
        fun b hb hvb => h5 b hb (by rw [hvb, mul_zero])
      exact ⟨g, 1, h3.ge, hg.continuousOn, hg.differentiableOn, hg0, hg1, by simpa using hgt,
        .inr hgv⟩
  · push Not at h2
    obtain ⟨g, hg, hg0, hg1, hgv⟩ := exists_quotient_of_ne_zero hu hv hI
      (fun s hs => (hreal s hs).1) (fun z hz => right_ne_zero_of_mul (h2 z hz)) hq hoff
    refine ⟨g, 0, Nat.zero_le _, hg.continuousOn, hg.differentiableOn, hg0, hg1, ?_, .inl hgv⟩
    simpa using hg.turn_eq_zero (div_ne_zero hp hq) fun z hz h3 => by
      rcases (show 0 ≤ z.im from hz).eq_or_lt with h4 | h4
      · exact hg0 z.re (by rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl (by simpa using h4)])
      · exact left_ne_zero_of_mul (h2 z h4) (by rw [← hgv z hz, h3, zero_mul])

end KnotContact

end
