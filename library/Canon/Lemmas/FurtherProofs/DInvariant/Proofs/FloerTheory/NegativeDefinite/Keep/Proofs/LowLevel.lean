import Canon.Lemmas.FloerTheory.NegativeDefinite.Keep.Perturbation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Patch
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.RegularLevel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Proofs.SaddleChart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.FiberwiseCritical

/-!
# The level below a saddle

A saddle is lifted near its centre.  Its old level is then regular, below the critical value, so
homeomorphic to the incoming end, and it differs from the punctured singular level only by a
circle with a tube: a filling whose meridian is `θ ↦ (1/4, θ/4)` in the chart.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Saddle.Punctured`: the punctured singular
  level.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Saddle.exists_lowFilling`: the incoming end
  as its filling. -/

open Set Function Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

open FloerTheory.NegativeDefinite.Perturbation

/-- The lift of the standard saddle near its centre. -/
def lift (τ : ℝ) (z : ℂ × ℂ) : ℝ :=
  (raised τ (‖z.2‖ ^ 2) - ‖z.2‖ ^ 2) * (1 - Real.smoothTransition (6 * ‖z.1‖ ^ 2 - 4))

/-- The lift is smooth. -/
theorem contDiff_lift (τ : ℝ) : ContDiff ℝ ∞ (lift τ) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => ‖z.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : ℂ × ℂ => ‖z.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
  exact (((contDiff_raised τ).comp h2).sub h2).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul h1).sub contDiff_const)))

variable {τ : ℝ}

/-- The lift is between zero and `τ`. -/
theorem lift_mem_Icc (hτ : 0 ≤ τ) (z : ℂ × ℂ) : lift τ z ∈ Icc 0 τ := by
  have h0 : 0 ≤ raised τ (‖z.2‖ ^ 2) - ‖z.2‖ ^ 2 := by
    rw [raised, add_sub_cancel_left]
    exact mul_nonneg hτ (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have h1 := raised_le (t := ‖z.2‖ ^ 2) hτ
  have h2 := Real.smoothTransition.nonneg (6 * ‖z.1‖ ^ 2 - 4)
  have h3 := Real.smoothTransition.le_one (6 * ‖z.1‖ ^ 2 - 4)
  exact ⟨mul_nonneg h0 (by linarith), (mul_le_of_le_one_right h0 (by linarith)).trans (by linarith)⟩

/-- The lift vanishes outside the unit bidisc. -/
theorem lift_of_notMem {z : ℂ × ℂ} (hz : z ∉ Metric.closedBall (0 : ℂ × ℂ) 1) : lift τ z = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, not_and_or, not_le,
    not_le] at hz
  rcases hz with h | h
  · rw [lift, Real.smoothTransition.one_of_one_le (by nlinarith), sub_self, mul_zero]
  · rw [lift, raised_of_ge (by nlinarith), sub_self, zero_mul]

/-- Over the inner part the lift is that of the second coordinate. -/
theorem lift_of_le {z : ℂ × ℂ} (hz : ‖z.1‖ ^ 2 ≤ 2 / 3) :
    lift τ z = raised τ (‖z.2‖ ^ 2) - ‖z.2‖ ^ 2 := by
  rw [lift, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- The zero set of the lifted saddle. -/
theorem saddle_add_lift_eq_zero_iff (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 6) (z : ℂ × ℂ) :
    -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 + lift τ z = 0 ↔ ‖z.1‖ ^ 2 = raised τ (‖z.2‖ ^ 2) := by
  rcases le_or_gt (1 / 2) (‖z.2‖ ^ 2) with h | h
  · rw [lift, raised_of_ge h, sub_self, zero_mul, add_zero]
    constructor <;> intro e <;> linarith
  · constructor <;> intro e
    · have := (lift_mem_Icc hτ z).2
      rw [lift_of_le (show ‖z.1‖ ^ 2 ≤ 2 / 3 by linarith)] at e
      linarith
    · have := raised_le (t := ‖z.2‖ ^ 2) hτ
      rw [lift_of_le (show ‖z.1‖ ^ 2 ≤ 2 / 3 by linarith)]
      linarith

/-- The only critical point of the lifted saddle is the origin. -/
theorem eq_zero_of_fderiv_saddle_add_lift (hτ : 0 ≤ τ) (hd : ∀ t, 0 < deriv (raised τ) t)
    {z : ℂ × ℂ}
    (hz : fderiv ℝ (fun z : ℂ × ℂ => -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 + lift τ z) z = 0) : z = 0 := by
  set h : ℂ × ℂ → ℝ := fun z => -‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 + lift τ z
  have hs : ContDiff ℝ ∞ h :=
    ((((contDiff_norm_sq ℝ).comp contDiff_fst).neg).add
      ((contDiff_norm_sq ℝ).comp contDiff_snd)).add (contDiff_lift τ)
  have hF : HasFDerivAt h (0 : ℂ × ℂ →L[ℝ] ℝ) z :=
    hz ▸ (hs.differentiable (by simp) z).hasFDerivAt
  have hsq : ∀ a : ℂ, HasDerivAt (fun s : ℝ => ‖(1 + s) • a‖ ^ 2) (2 * ‖a‖ ^ 2) 0 := fun a => by
    have e : (fun s : ℝ => ‖(1 + s) • a‖ ^ 2) = fun s : ℝ => (1 + s) ^ 2 * ‖a‖ ^ 2 := by
      funext s
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).mul_const (‖a‖ ^ 2)
  have hline : ∀ a : ℂ, HasDerivAt (fun s : ℝ => (1 + s) • a) a 0 := fun a => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const a
  -- along the first coordinate
  have h1 : z.1 = 0 := by
    have hc : HasDerivAt (fun s : ℝ => ((1 + s) • z.1, z.2)) (z.1, 0) 0 :=
      (hline z.1).prodMk (hasDerivAt_const _ _)
    have h0 : HasDerivAt (fun s : ℝ => h ((1 + s) • z.1, z.2)) 0 0 := by
      simpa [comp_def] using hF.comp_hasDerivAt_of_eq 0 hc (by simp)
    set δ := raised τ (‖z.2‖ ^ 2) - ‖z.2‖ ^ 2
    have hδ : 0 ≤ δ := by
      simp only [δ, raised, add_sub_cancel_left]
      exact mul_nonneg hτ (sub_nonneg.2 (Real.smoothTransition.le_one _))
    set T := Real.smoothTransition
    have hT : HasDerivAt T (deriv T (6 * ‖z.1‖ ^ 2 - 4)) (6 * ‖z.1‖ ^ 2 - 4) :=
      (Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by simp) _).hasDerivAt
    have hT0 : 0 ≤ deriv T (6 * ‖z.1‖ ^ 2 - 4) := Real.smoothTransition.monotone.deriv_nonneg
    have hd1 := ((hsq z.1).neg.add_const (‖z.2‖ ^ 2)).add
      (((hT.comp_of_eq 0 (((hsq z.1).const_mul 6).sub_const 4) (by simp)).const_sub 1).const_mul δ)
    have e := hd1.unique h0
    have : 2 * ‖z.1‖ ^ 2 * (1 + δ * deriv T (6 * ‖z.1‖ ^ 2 - 4) * 6) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · simpa using h
    · nlinarith [mul_nonneg hδ hT0]
  -- along the second coordinate
  refine Prod.ext h1 (by_contra fun h2 => ?_)
  have hc : HasDerivAt (fun s : ℝ => (z.1, (1 + s) • z.2)) (0, z.2) 0 :=
    (hasDerivAt_const _ _).prodMk (hline z.2)
  have h0 : HasDerivAt (fun s : ℝ => h (z.1, (1 + s) • z.2)) 0 0 := by
    simpa [comp_def] using hF.comp_hasDerivAt_of_eq 0 hc (by simp)
  have e : (fun s : ℝ => h (z.1, (1 + s) • z.2)) = fun s : ℝ => raised τ (‖(1 + s) • z.2‖ ^ 2) := by
    funext s
    simp only [h]
    rw [lift_of_le (by simp [h1]; norm_num), h1, norm_zero]
    ring
  rw [e] at h0
  have hr : HasDerivAt (raised τ) (deriv (raised τ) (‖z.2‖ ^ 2)) (‖z.2‖ ^ 2) :=
    (((contDiff_raised τ).differentiable (by simp)) _).hasDerivAt
  have hne := (hr.comp_of_eq 0 (hsq z.2) (by simp)).unique h0
  have : 0 < ‖z.2‖ := norm_pos_iff.2 h2
  exact (mul_pos (hd _) (by positivity)).ne' hne

/-- The open ball of radius `√2/4` takes the unit circle to that of radius `1/4`. -/
theorem univBall_circle (θ : Circle) :
    OpenPartialHomeomorph.univBall (0 : ℂ) (Real.sqrt 2 / 4) (θ : ℂ) =
      ((1 / 4 : ℝ) : ℂ) * θ := by
  simp only [OpenPartialHomeomorph.univBall, dif_pos (show 0 < Real.sqrt 2 / 4 by positivity)]
  show (Real.sqrt 2 / 4) • (Real.sqrt (1 + ‖(θ : ℂ)‖ ^ 2))⁻¹ • (θ : ℂ) +ᵥ (0 : ℂ) = _
  rw [Circle.norm_coe, vadd_eq_add, add_zero, smul_smul, Complex.real_smul]
  congr 2
  rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]
  field_simp

namespace Saddle

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} (S : Saddle W)

/-- The value at the saddle. -/
@[reducible] def value : ℝ := S.fn.toFun (S.chart 0)

/-- The singular level without the saddle. -/
@[reducible] def Punctured : Type := {x : W.carrier // S.fn.toFun x = S.value ∧ x ≠ S.chart 0}

/-- The chart is an open embedding. -/
theorem isOpenEmbedding_chart : IsOpenEmbedding S.chart :=
  .of_continuous_injective_isOpenMap S.isLocalDiffeomorph_chart.contMDiff.continuous
    S.injective_chart S.isLocalDiffeomorph_chart.isOpenMap

/-- A point of the bidisc is on the level exactly when its coordinates have one length. -/
theorem fn_chart_eq_value_iff {z : ℂ × ℂ} (hz : ‖z‖ ≤ 2) :
    S.fn.toFun (S.chart z) = S.value ↔ ‖z.1‖ = ‖z.2‖ := by
  rw [Prod.norm_def, max_le_iff] at hz
  rw [S.fn_chart z hz.1 hz.2, add_eq_left, mul_eq_zero, or_iff_right S.scale_pos.ne', neg_add_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- The lifted function. -/
def lifted (τ : ℝ) (x : W.carrier) : ℝ :=
  S.fn.toFun x + extend S.chart (fun z => S.scale * lift τ z) 0 x

/-- The lifted function on the chart. -/
theorem lifted_chart (z : ℂ × ℂ) :
    S.lifted τ (S.chart z) = S.fn.toFun (S.chart z) + S.scale * lift τ z :=
  congrArg _ (S.injective_chart.extend_apply _ _ z)

/-- Off the unit bidisc nothing is changed. -/
theorem lifted_of_notMem {x : W.carrier} (hx : x ∉ S.chart '' Metric.closedBall 0 1) :
    S.lifted τ x = S.fn.toFun x := by
  by_cases h : x ∈ range S.chart
  · obtain ⟨z, rfl⟩ := h
    rw [S.lifted_chart, lift_of_notMem fun hz => hx ⟨z, hz, rfl⟩, mul_zero, add_zero]
  · rw [lifted, extend_apply' _ _ _ h, Pi.zero_apply, add_zero]

/-- The lifted function is adapted, its only critical point the saddle. -/
theorem exists_liftedFunction (hτ : 0 < τ) (hτ' : τ ≤ 1 / 6)
    (hd : ∀ t, 0 < deriv (raised τ) t) :
    ∃ G : BordismB.AdaptedMorseFunction W, G.toFun = S.lifted τ ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x → x = S.chart 0 := by
  have hs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (S.lifted τ) :=
    S.fn.contMDiff_toFun.add (Manifold.contMDiff_extend_zero S.isLocalDiffeomorph_chart
      S.injective_chart ((contDiff_const.mul (contDiff_lift τ)).contMDiff)
      (isCompact_closedBall (0 : ℂ × ℂ) 1)
      fun z hz => by rw [lift_of_notMem hz, mul_zero])
  have hcl : IsClosed (S.chart '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall _ _).image S.isOpenEmbedding_chart.continuous).isClosed
  have hoff : ∀ {x}, x ∉ S.chart '' Metric.closedBall 0 1 → S.lifted τ =ᶠ[𝓝 x] S.fn.toFun :=
    fun hx => by
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
      exact S.lifted_of_notMem hy
  have hbd : ∀ z ∈ Metric.closedBall (0 : ℂ × ℂ) 1,
      S.lifted τ (S.chart z) ∈ Ioo (0 : ℝ) 1 ∧ S.fn.toFun (S.chart z) ∈ Ioo (0 : ℝ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hz
    refine ⟨?_, S.fn_chart_mem_Ioo z⟩
    obtain ⟨hl, hu⟩ := lift_mem_Icc hτ.le z
    obtain ⟨hb, hb'⟩ := S.value_bounds
    rw [S.lifted_chart, S.fn_chart z (by linarith) (by linarith)]
    have := S.scale_pos
    constructor <;> nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖,
      pow_le_pow_left₀ (norm_nonneg z.1) hz.1 2, pow_le_pow_left₀ (norm_nonneg z.2) hz.2 2]
  have hpre : ∀ a : ℝ, a ∉ Ioo (0 : ℝ) 1 → S.lifted τ ⁻¹' {a} = S.fn.toFun ⁻¹' {a} := by
    intro a ha
    ext x
    show S.lifted τ x = a ↔ S.fn.toFun x = a
    by_cases hx : x ∈ S.chart '' Metric.closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hx
      exact iff_of_false (fun e => ha (e ▸ (hbd z hz).1)) fun e => ha (e ▸ (hbd z hz).2)
    · rw [S.lifted_of_notMem hx]
  have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) (S.lifted τ) x → x = S.chart 0 := by
    intro x hx
    by_cases hx' : x ∈ S.chart '' Metric.closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hx'
      have hev : S.lifted τ ∘ S.chart =ᶠ[𝓝 z] fun w =>
          S.value + S.scale * (-‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 + lift τ w) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖z‖ < 2 by linarith)] with w hw
        have hw' : max ‖w.1‖ ‖w.2‖ < 2 := hw
        rw [comp_apply, S.lifted_chart, S.fn_chart w (le_max_left _ _ |>.trans hw'.le)
          (le_max_right _ _ |>.trans hw'.le)]
        ring
      have h2 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (S.lifted τ ∘ S.chart) z = 0 := by
        rw [mfderiv_comp z ((hs _).mdifferentiableAt (by simp))
          ((S.isLocalDiffeomorph_chart z).mdifferentiableAt (by simp)), hx.2]
        rfl
      have hds : Differentiable ℝ fun w : ℂ × ℂ => -‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 + lift τ w :=
        (((((contDiff_norm_sq ℝ).comp contDiff_fst).neg).add
          ((contDiff_norm_sq ℝ).comp contDiff_snd)).add (contDiff_lift τ)).differentiable
          (n := (⊤ : ℕ∞)) (by simp)
      rw [mfderiv_eq_fderiv, hev.fderiv_eq] at h2
      rw [fderiv_const_add, fderiv_const_mul (hds z)] at h2
      rw [eq_zero_of_fderiv_saddle_add_lift hτ.le hd
        ((smul_eq_zero.1 h2).resolve_left S.scale_pos.ne')]
    · exact S.eq_of_isCriticalPoint x
        ((Manifold.isCriticalPoint_congr_of_eventuallyEq (hoff hx')).1 hx)
  refine ⟨{
    toFun := S.lifted τ
    contMDiff_toFun := hs
    preimage_zero := (hpre 0 (by simp)).trans S.fn.preimage_zero
    preimage_one := (hpre 1 (by simp)).trans S.fn.preimage_one
    mem_Icc := fun x => ?_
    nondegenerate := fun x hx => ?_
    isInteriorPoint := fun x hx => hcrit x hx ▸ S.isInteriorPoint_chart 0
    injOn := fun x hx y hy _ => (hcrit x hx).trans (hcrit y hy).symm }, rfl, hcrit⟩
  · by_cases hx : x ∈ S.chart '' Metric.closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hx
      exact Ioo_subset_Icc_self (hbd z hz).1
    · rw [S.lifted_of_notMem hx]
      exact S.fn.mem_Icc x
  · obtain rfl := hcrit x hx
    have hV : IsOpen {z : ℂ × ℂ | ‖z.1‖ ^ 2 < 2 / 3 ∧ ‖z.2‖ ^ 2 < 1 / 4} :=
      (isOpen_lt (continuous_fst.norm.pow 2) continuous_const).inter
        (isOpen_lt (continuous_snd.norm.pow 2) continuous_const)
    have hev : ∀ᶠ y in 𝓝 (S.chart 0), S.lifted τ y = S.fn.toFun y + S.scale * τ := by
      filter_upwards [(S.isOpenEmbedding_chart.isOpenMap _ hV).mem_nhds
        ⟨0, by simp, rfl⟩] with y hy
      obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := hy
      rw [S.lifted_chart, lift_of_le h1.le, raised_of_le h2.le, add_sub_cancel_left]
    rw [Manifold.isNondegenerateCriticalPoint_congr_add_const (S.isInteriorPoint_chart 0)
      ((S.fn.contMDiff_toFun _).of_le (by norm_cast)) hev]
    exact S.fn.nondegenerate _ ((Manifold.isCriticalPoint_congr_add_const hev).1 hx)

/-- **The incoming end fills the punctured singular level.**  There is a filling of the
punctured singular level by the incoming end, with meridian the circle `θ ↦ (1/4, θ/4)` of the
chart. -/
theorem exists_lowFilling [ConnectedSpace M.carrier] :
    ∃ F : TubeFilling M.carrier S.Punctured,
      ∀ θ, (F.meridian θ).1 = S.chart ((1 / 4 : ℝ), (1 / 4 : ℝ) * θ) := by
  obtain ⟨τ₀, hτ₀, hsmall⟩ := exists_small
  obtain ⟨τ, hτ, hτlt, hτ'⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < τ₀ ∧ τ ≤ 1 / 6 :=
    ⟨min (τ₀ / 2) (1 / 6), lt_min (by linarith) (by norm_num),
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨G, hG, hcrit⟩ := S.exists_liftedFunction hτ hτ' (hsmall τ hτ hτlt)
  have hi := S.isOpenEmbedding_chart
  obtain ⟨hb, hb'⟩ := S.value_bounds
  obtain ⟨e⟩ := nonempty_homeomorph_lowLevel G (c := S.value)
    (by linarith [S.scale_pos]) (by linarith [S.scale_pos]) fun x hx hxc => by
      have e1 : S.lifted τ (S.chart 0) = S.value + S.scale * τ := by
        rw [S.lifted_chart, lift_of_le (by simp; norm_num), raised_of_le (by simp),
          add_sub_cancel_left]
      rw [hcrit x hxc, hG, e1] at hx
      nlinarith [S.scale_pos]
  rw [hG] at e
  -- the radii
  set R : ℂ → ℝ := fun w => Real.sqrt (raised τ (‖w‖ ^ 2))
  have hRpos : ∀ w, 0 < R w := fun w => Real.sqrt_pos.2 (raised_pos hτ (sq_nonneg _))
  have hRc : Continuous R :=
    ((contDiff_raised τ).continuous.comp (continuous_norm.pow 2)).sqrt
  have hR2 : ∀ w, R w ^ 2 = raised τ (‖w‖ ^ 2) := fun w =>
    Real.sq_sqrt (raised_pos hτ (sq_nonneg _)).le
  have hRlt : ∀ w : ℂ, ‖w‖ < 2 → R w < 2 := fun w hw => by
    have h1 := raised_le (t := ‖w‖ ^ 2) hτ.le
    by_cases h : 1 / 2 ≤ ‖w‖ ^ 2
    · nlinarith [hR2 w, raised_of_ge (τ := τ) h, hRpos w, norm_nonneg w]
    · nlinarith [hR2 w, hRpos w]
  set V : Set (ℂ × ℂ) := Metric.ball 0 2
  set K : Set (ℂ × ℂ) := Metric.closedBall 0 1
  have hV : ∀ {z : ℂ × ℂ}, z ∈ V ↔ ‖z.1‖ < 2 ∧ ‖z.2‖ < 2 := fun {z} => by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  have hK : ∀ {z : ℂ × ℂ}, z ∉ K ↔ 1 < ‖z.1‖ ∨ 1 < ‖z.2‖ := fun {z} => by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, not_and_or, not_le,
      not_le]
  have hKV : K ⊆ V := Metric.closedBall_subset_ball (by norm_num)
  set A : Set W.carrier := {x | S.lifted τ x = S.value}
  set Z : Set W.carrier := {x | S.fn.toFun x = S.value ∧ x ≠ S.chart 0}
  set C : Set W.carrier := S.chart '' {z | ‖z.1‖ ^ 2 = τ ∧ z.2 = 0}
  have hA : ∀ {z : ℂ × ℂ}, z ∈ V → (S.chart z ∈ A ↔ ‖z.1‖ = R z.2) := fun {z} hz => by
    obtain ⟨h1, h2⟩ := hV.1 hz
    show S.lifted τ _ = _ ↔ _
    rw [S.lifted_chart, S.fn_chart z h1.le h2.le, add_assoc, ← mul_add, add_eq_left, mul_eq_zero,
      or_iff_right S.scale_pos.ne', saddle_add_lift_eq_zero_iff hτ.le hτ', ← hR2,
      sq_eq_sq₀ (norm_nonneg _) (hRpos _).le]
  have hZ : ∀ {z : ℂ × ℂ}, z ∈ V → (S.chart z ∈ Z ↔ ‖z.1‖ = ‖z.2‖ ∧ z ≠ 0) := fun {z} hz => by
    refine and_congr (S.fn_chart_eq_value_iff (mem_ball_zero_iff.1 hz).le) ?_
    exact S.injective_chart.ne_iff
  have hoffA : ∀ x, x ∉ S.chart '' V → (x ∈ A ↔ S.fn.toFun x = S.value) := fun x hx => by
    show S.lifted τ x = _ ↔ _
    rw [S.lifted_of_notMem fun h => hx (image_mono hKV h)]
  have hC : ∀ {z : ℂ × ℂ}, z ∈ V → S.chart z ∈ A → (S.chart z ∈ C ↔ z.2 = 0) := fun {z} hz hzA => by
    refine ⟨fun ⟨w, ⟨_, hw⟩, hwz⟩ => S.injective_chart hwz ▸ hw, fun h => ⟨z, ⟨?_, h⟩, rfl⟩⟩
    rw [(hA hz).1 hzA, hR2, h, norm_zero, raised_of_le (by norm_num)]
    ring
  set f : ℂ × ℂ → ℂ × ℂ := fun z => ((R z.2 / ‖z.1‖) • z.1, z.2)
  set g : ℂ × ℂ → ℂ × ℂ := fun z => ((‖z.2‖ / ‖z.1‖) • z.1, z.2)
  have hnorm : ∀ (a : ℝ) (w : ℂ), 0 ≤ a → w ≠ 0 → ‖(a / ‖w‖) • w‖ = a := fun a w ha hw => by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  have hZne : ∀ {z : ℂ × ℂ}, z ∈ V → S.chart z ∈ Z → z.1 ≠ 0 ∧ z.2 ≠ 0 := fun {z} hz h => by
    obtain ⟨h1, h2⟩ := (hZ hz).1 h
    have : z.2 ≠ 0 := fun e => h2 (Prod.ext (norm_eq_zero.1 (by rw [h1, e, norm_zero])) e)
    exact ⟨fun e => this (norm_eq_zero.1 (by rw [← h1, e, norm_zero])), this⟩
  have hAne : ∀ {z : ℂ × ℂ}, z ∈ V → S.chart z ∈ A → z.1 ≠ 0 := fun {z} hz h e => by
    have := (hA hz).1 h
    rw [e, norm_zero] at this
    exact (hRpos _).ne this
  -- there
  have hf : ∀ {z : ℂ × ℂ}, z ∈ V → S.chart z ∈ Z →
      f z ∈ V ∧ S.chart (f z) ∈ A \ C ∧ g (f z) = z := fun {z} hz h => by
    obtain ⟨h1, h2⟩ := hZne hz h
    have hn : ‖(f z).1‖ = R z.2 := hnorm _ _ (hRpos _).le h1
    have hfV : f z ∈ V := hV.2 ⟨by rw [hn]; exact hRlt _ (hV.1 hz).2, (hV.1 hz).2⟩
    have hfA : S.chart (f z) ∈ A := (hA hfV).2 hn
    refine ⟨hfV, ⟨hfA, fun hc => h2 ((hC hfV hfA).1 hc)⟩, Prod.ext ?_ rfl⟩
    show (‖(f z).2‖ / ‖(f z).1‖) • (f z).1 = z.1
    rw [hn, show (f z).2 = z.2 from rfl, show (f z).1 = (R z.2 / ‖z.1‖) • z.1 from rfl, smul_smul,
      ← ((hZ hz).1 h).1]
    have := norm_ne_zero_iff.2 h1
    have := (hRpos z.2).ne'
    rw [show ‖z.1‖ / R z.2 * (R z.2 / ‖z.1‖) = 1 by field_simp, one_smul]
  -- back
  have hg : ∀ {z : ℂ × ℂ}, z ∈ V → S.chart z ∈ A → S.chart z ∉ C →
      g z ∈ V ∧ S.chart (g z) ∈ Z ∧ f (g z) = z := fun {z} hz h hc => by
    have h1 := hAne hz h
    have h2 : z.2 ≠ 0 := fun e => hc ((hC hz h).2 e)
    have hn : ‖(g z).1‖ = ‖z.2‖ := hnorm _ _ (norm_nonneg _) h1
    have hgV : g z ∈ V := hV.2 ⟨by rw [hn]; exact (hV.1 hz).2, (hV.1 hz).2⟩
    refine ⟨hgV, (hZ hgV).2 ⟨hn, fun e => h2 (congrArg Prod.snd e)⟩, Prod.ext ?_ rfl⟩
    show (R (g z).2 / ‖(g z).1‖) • (g z).1 = z.1
    rw [hn, show (g z).2 = z.2 from rfl, show (g z).1 = (‖z.2‖ / ‖z.1‖) • z.1 from rfl, smul_smul,
      ← (hA hz).1 h]
    have := norm_ne_zero_iff.2 h1
    have := norm_ne_zero_iff.2 h2
    rw [show ‖z.1‖ / ‖z.2‖ * (‖z.2‖ / ‖z.1‖) = 1 by field_simp, one_smul]
  have hidf : ∀ z ∈ V \ K, S.chart z ∈ Z → f z = z := fun z hz h => by
    obtain ⟨h1, h2⟩ := (hZ hz.1).1 h
    have hlarge : 1 / 2 ≤ ‖z.2‖ ^ 2 := by
      rcases hK.1 hz.2 with h | h <;> nlinarith
    have hR : R z.2 = ‖z.2‖ := by
      show Real.sqrt _ = _
      rw [raised_of_ge hlarge, Real.sqrt_sq (norm_nonneg _)]
    refine Prod.ext ?_ rfl
    show (R z.2 / ‖z.1‖) • z.1 = z.1
    rw [hR, ← h1, div_self (norm_ne_zero_iff.2 (hZne hz.1 h).1), one_smul]
  have hidg : ∀ z ∈ V \ K, S.chart z ∈ A → g z = z := fun z hz h => by
    have h1 := (hA hz.1).1 h
    have hlarge : 1 / 2 ≤ ‖z.2‖ ^ 2 := by
      rcases hK.1 hz.2 with h | h
      · nlinarith [hR2 z.2, raised_le (t := ‖z.2‖ ^ 2) hτ.le]
      · nlinarith
    have hR : R z.2 = ‖z.2‖ := by
      show Real.sqrt _ = _
      rw [raised_of_ge hlarge, Real.sqrt_sq (norm_nonneg _)]
    refine Prod.ext ?_ rfl
    show (‖z.2‖ / ‖z.1‖) • z.1 = z.1
    rw [← hR, ← h1, div_self (norm_ne_zero_iff.2 (hAne hz.1 h)), one_smul]
  have hfc : ContinuousOn f (V ∩ S.chart ⁻¹' Z) :=
    (((hRc.comp continuous_snd).continuousOn.div continuous_fst.norm.continuousOn
      fun z hz => norm_ne_zero_iff.2 (hZne hz.1 hz.2).1).smul continuous_fst.continuousOn).prodMk
      continuous_snd.continuousOn
  have hgc : ContinuousOn g (V ∩ S.chart ⁻¹' A) :=
    ((continuous_snd.norm.continuousOn.div continuous_fst.norm.continuousOn
      fun z hz => norm_ne_zero_iff.2 (hAne hz.1 hz.2)).smul continuous_fst.continuousOn).prodMk
      continuous_snd.continuousOn
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hto : ∀ x ∈ Z, patch S.chart V f x ∈ A \ C ∧ patch S.chart V g (patch S.chart V f x) = x := by
    intro x hx
    by_cases h : x ∈ S.chart '' V
    · obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := hf hz hx
      rw [patch_apply hi.injective hz, patch_apply hi.injective h1, h3]
      exact ⟨h2, rfl⟩
    · rw [patch_of_notMem hi.injective h, patch_of_notMem hi.injective h]
      refine ⟨⟨(hoffA x h).2 hx.1, ?_⟩, rfl⟩
      rintro ⟨w, ⟨hw, hw2⟩, hwx⟩
      refine h ⟨w, hV.2 ⟨?_, by simp [hw2]⟩, hwx⟩
      nlinarith [norm_nonneg w.1]
  have hfrom : ∀ x ∈ A \ C,
      patch S.chart V g x ∈ Z ∧ patch S.chart V f (patch S.chart V g x) = x := by
    intro x hx
    by_cases h : x ∈ S.chart '' V
    · obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := hg hz hx.1 hx.2
      rw [patch_apply hi.injective hz, patch_apply hi.injective h1, h3]
      exact ⟨h2, rfl⟩
    · rw [patch_of_notMem hi.injective h, patch_of_notMem hi.injective h]
      exact ⟨⟨(hoffA x h).1 hx.1, fun e => h ⟨0, hV.2 (by simp), e.symm⟩⟩, rfl⟩
  let d : S.Punctured ≃ₜ {a : {x : W.carrier // S.lifted τ x = S.value} // a.1 ∉ C} :=
    { toFun := fun x => ⟨⟨patch S.chart V f x.1, (hto _ x.2).1.1⟩, (hto _ x.2).1.2⟩
      invFun := fun a => ⟨patch S.chart V g a.1.1, (hfrom _ ⟨a.1.2, a.2⟩).1⟩
      left_inv := fun x => Subtype.ext (hto _ x.2).2
      right_inv := fun a => Subtype.ext (Subtype.ext (hfrom _ ⟨a.1.2, a.2⟩).2)
      continuous_toFun := ((continuousOn_patch hi Metric.isOpen_ball hKc hKV hfc hidf).comp_continuous
        continuous_subtype_val fun x => x.2).subtype_mk _ |>.subtype_mk _
      continuous_invFun := ((continuousOn_patch hi Metric.isOpen_ball hKc hKV hgc hidg).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun a => a.1.2).subtype_mk _ }
  have hCc : IsClosed C := by
    refine (IsCompact.image ?_ hi.continuous).isClosed
    refine (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset ?_ fun z ⟨h1, h2⟩ => ?_
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)
    · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, h2, norm_zero, max_le_iff]
      exact ⟨by nlinarith [norm_nonneg z.1], zero_le_one⟩
  -- the tube
  set r : ℝ := Real.sqrt 2 / 4
  have hr : 0 < r := by positivity
  have hr2 : r ^ 2 = 1 / 8 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  set σ := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hσlt : ∀ w, ‖σ w‖ < r := fun w => by
    have h : σ w ∈ Metric.ball (0 : ℂ) r := by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
      exact σ.map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ w)
    exact mem_ball_zero_iff.1 h
  set t₁ : Circle × ℂ → ℂ × ℂ := fun p => (R (σ p.2) • (p.1 : ℂ), σ p.2)
  have ht₁ : ∀ p, t₁ p ∈ V ∧ ‖(t₁ p).1‖ = R (σ p.2) := fun p => by
    have hn : ‖(t₁ p).1‖ = R (σ p.2) := by
      show ‖R (σ p.2) • (p.1 : ℂ)‖ = _
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hRpos _).le]
    have h8 : ‖σ p.2‖ < 2 := by nlinarith [hσlt p.2, norm_nonneg (σ p.2)]
    exact ⟨hV.2 ⟨by rw [hn]; exact hRlt _ h8, h8⟩, hn⟩
  set T₀ : Set (ℂ × ℂ) := {z | ‖z.1‖ = R z.2 ∧ ‖z.2‖ < r}
  let e₀ : Circle × ℂ ≃ₜ T₀ :=
    { toFun := fun p => ⟨t₁ p, (ht₁ p).2, hσlt _⟩
      invFun := fun z => (⟨(‖z.1.1‖ : ℂ)⁻¹ * z.1.1, mem_sphere_zero_iff_norm.2 (by
        have := (z.2.1.trans_ne (hRpos _).ne' : ‖z.1.1‖ ≠ 0)
        simp [this])⟩, σ.symm z.1.2)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (σ.left_inv (by
          rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ _))
        show (‖(t₁ p).1‖ : ℂ)⁻¹ * (R (σ p.2) • (p.1 : ℂ)) = p.1
        rw [(ht₁ p).2, Complex.real_smul, ← mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hRpos _).ne'), one_mul]
      right_inv := fun z => by
        have h2 : σ (σ.symm z.1.2) = z.1.2 := σ.right_inv (by
          rw [OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
          exact mem_ball_zero_iff.2 z.2.2)
        refine Subtype.ext (Prod.ext ?_ h2)
        show R (σ (σ.symm z.1.2)) • ((‖z.1.1‖ : ℂ)⁻¹ * z.1.1) = z.1.1
        rw [h2, ← z.2.1, Complex.real_smul, ← mul_assoc, mul_inv_cancel₀
          (Complex.ofReal_ne_zero.2 (z.2.1.trans_ne (hRpos _).ne')), one_mul]
      continuous_toFun := ((((hRc.comp (OpenPartialHomeomorph.continuous_univBall _ _)).comp
        continuous_snd).smul (continuous_subtype_val.comp continuous_fst)).prodMk
          ((OpenPartialHomeomorph.continuous_univBall _ _).comp continuous_snd)).subtype_mk _
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk (Continuous.mul
          (Continuous.inv₀ (by fun_prop) fun z => Complex.ofReal_ne_zero.2
            (z.2.1.trans_ne (hRpos _).ne')) (by fun_prop)) _) ?_
        exact (OpenPartialHomeomorph.continuousOn_univBall_symm (0 : ℂ) r).comp_continuous
          (continuous_snd.comp continuous_subtype_val) fun z => mem_ball_zero_iff.2 z.2.2 }
  set tube : Circle × ℂ → {x : W.carrier // S.lifted τ x = S.value} :=
    fun p => ⟨S.chart (t₁ p), (hA (ht₁ p).1).2 (ht₁ p).2⟩
  have htube : IsOpenEmbedding tube := by
    refine ⟨IsEmbedding.of_comp (g := Subtype.val) ?_ continuous_subtype_val
      (hi.isEmbedding.comp (IsEmbedding.subtypeVal.comp e₀.isEmbedding)), ?_⟩
    · exact (hi.continuous.comp (continuous_subtype_val.comp e₀.continuous)).subtype_mk _
    · have hr' : range tube = Subtype.val ⁻¹' (S.chart '' (V ∩ {z | ‖z.2‖ < r})) := by
        refine Subset.antisymm ?_ fun a ha => ?_
        · rintro _ ⟨p, rfl⟩
          exact ⟨t₁ p, ⟨(ht₁ p).1, hσlt _⟩, rfl⟩
        · obtain ⟨z, ⟨hz, hzr⟩, hza⟩ := ha
          have hzA : S.chart z ∈ A := by rw [hza]; exact a.2
          refine ⟨e₀.symm ⟨z, (hA hz).1 hzA, hzr⟩, Subtype.ext ?_⟩
          show S.chart (e₀ (e₀.symm _)).1 = a.1
          rw [e₀.apply_symm_apply]
          exact hza
      rw [hr']
      exact (hi.isOpenMap _ (Metric.isOpen_ball.inter
        (isOpen_lt continuous_snd.norm continuous_const))).preimage continuous_subtype_val
  set z₁ : Circle → ℂ × ℂ := fun θ => (((1 / 4 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ) * θ)
  have hn1 : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hn2 : ∀ θ : Circle, ‖((1 / 4 : ℝ) : ℂ) * θ‖ = 1 / 4 := fun θ => by
    rw [norm_mul, hn1, Circle.norm_coe, mul_one]
  have hz₁ : ∀ θ, z₁ θ ∈ V ∧ S.chart (z₁ θ) ∈ Z := fun θ => by
    have hv : z₁ θ ∈ V := hV.2 ⟨by rw [hn1]; norm_num, by rw [hn2]; norm_num⟩
    refine ⟨hv, (hZ hv).2 ⟨hn1.trans (hn2 θ).symm, fun h => ?_⟩⟩
    have h' : ‖(z₁ θ).1‖ = ‖(0 : ℂ)‖ := congrArg (fun z => ‖z.1‖) h
    rw [hn1, norm_zero] at h'
    norm_num at h'
  let meridian : C(Circle, S.Punctured) :=
    ⟨fun θ => ⟨S.chart (z₁ θ), (hz₁ θ).2⟩, (hi.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hσθ : ∀ θ : Circle, σ (θ : ℂ) = ((1 / 4 : ℝ) : ℂ) * θ := univBall_circle
  let F : TubeFilling {x : W.carrier // S.lifted τ x = S.value} S.Punctured :=
    { tube := ⟨tube, htube.continuous⟩
      incl := ⟨fun x => (d x).1, continuous_subtype_val.comp d.continuous⟩
      isOpenEmbedding_tube := htube
      isOpenEmbedding_incl :=
        (hCc.isOpen_compl.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp
          d.isOpenEmbedding
      range_incl := by
        show range (Subtype.val ∘ d) = _
        rw [d.surjective.range_comp, Subtype.range_coe_subtype]
        ext a
        show a.1 ∉ C ↔ a ∉ range fun z : Circle => tube (z, 0)
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨z, ⟨h1, h2⟩, hza⟩
          have hz : z ∈ V := hV.2 ⟨by nlinarith [norm_nonneg z.1], by simp [h2]⟩
          have hzA : S.chart z ∈ A := by rw [hza]; exact a.2
          refine ⟨(e₀.symm ⟨z, (hA hz).1 hzA, by simp [h2, hr]⟩).1, Subtype.ext ?_⟩
          have h0 : (e₀.symm ⟨z, (hA hz).1 hzA, by simp [h2, hr]⟩).2 = 0 := by
            show σ.symm z.2 = 0
            rw [h2]
            exact OpenPartialHomeomorph.univBall_symm_apply_center _ _
          show S.chart (t₁ (_, 0)) = a.1
          rw [show ((e₀.symm ⟨z, (hA hz).1 hzA, by simp [h2, hr]⟩).1, (0 : ℂ)) =
            e₀.symm ⟨z, (hA hz).1 hzA, by simp [h2, hr]⟩ from Prod.ext rfl h0.symm]
          show S.chart (e₀ (e₀.symm _)).1 = a.1
          rw [e₀.apply_symm_apply]
          exact hza
        · rintro ⟨θ, rfl⟩
          refine (hC (ht₁ _).1 ((hA (ht₁ _).1).2 (ht₁ _).2)).2 ?_
          show σ 0 = 0
          exact OpenPartialHomeomorph.univBall_apply_zero _ _
      meridian := meridian
      incl_meridian := fun θ => Subtype.ext <| by
        show patch S.chart V f (S.chart (z₁ θ)) = S.chart (t₁ (1, θ))
        rw [patch_apply hi.injective (hz₁ θ).1]
        congr 1
        refine Prod.ext ?_ ?_
        · show (R (((1 / 4 : ℝ) : ℂ) * θ) / ‖((1 / 4 : ℝ) : ℂ)‖) • ((1 / 4 : ℝ) : ℂ) =
            R (σ θ) • ((1 : Circle) : ℂ)
          rw [hσθ, hn1, Circle.coe_one, Complex.real_smul, Complex.real_smul]
          push_cast
          ring
        · show (z₁ θ).2 = σ θ
          rw [hσθ] }
  exact ⟨F.map e.symm (Homeomorph.refl _), fun θ => rfl⟩

end Saddle

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
