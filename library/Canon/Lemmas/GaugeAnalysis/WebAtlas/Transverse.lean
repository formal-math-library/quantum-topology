/-
Normal vector fields from complex functions vanishing transversely on an edge.
-/
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.GaugeAnalysis.WebAtlas.EdgeFrame

/-!
# Normal vectors from transverse functions

A complex function with surjective derivative that vanishes on an edge singles out, at each point
of the edge, a conformal identification of the plane of its values with the normal plane: the
conformal part of the transpose of its derivative.  It is normal to the edge and has positive
symmetric part, so that such normal fields may be averaged.

## Main results

* `GaugeAnalysis.WebAtlas.IsTransverse.positive`: the positivity.
* `GaugeAnalysis.WebAtlas.exists_multiplier`: two frames of a normal field differ by a complex factor.
-/

open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open Set Filter InstantonWeb InstantonWeb.FlatModel Complex

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- The gradient of a real function. -/
def gradVec (f : E3 → ℝ) (q : E3) : E3 :=
  pt (fderiv ℝ f q (EuclideanSpace.single 0 1)) (fderiv ℝ f q (EuclideanSpace.single 1 1))
    (fderiv ℝ f q (EuclideanSpace.single 2 1))

theorem inner_gradVec (f : E3 → ℝ) (q v : E3) : ⟪gradVec f q, v⟫ = fderiv ℝ f q v := by
  have e : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := coord_ext fun k => by fin_cases k <;> simp
  conv_rhs => rw [e, map_add, map_add, map_smul, map_smul, map_smul]
  simp [inner_eq, gradVec]
  ring

theorem contDiffAt_gradVec {f : E3 → ℝ} {U : Set E3} {x : E3} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) : ContDiffAt ℝ ∞ (gradVec f) x := by
  have h := (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hx)
  refine contDiffAt_euclidean.2 fun k => ?_
  fin_cases k <;> exact h.clm_apply contDiffAt_const

variable {K : Web}

/-- The gradient of the real part. -/
def gradRe (u : E3 → ℂ) (q : E3) : E3 := gradVec (fun y => (u y).re) q

/-- The gradient of the imaginary part. -/
def gradIm (u : E3 → ℂ) (q : E3) : E3 := gradVec (fun y => (u y).im) q

/-- The unit vector common to the kernels of the two gradients. -/
def coTangent (u : E3 → ℂ) (q : E3) : E3 := unit (cross (gradRe u q) (gradIm u q))

/-- The image of `1` in the normal plane. -/
def lift₁ (u : E3 → ℂ) (q : E3) : E3 := gradRe u q + cross (gradIm u q) (coTangent u q)

/-- The image of `I` in the normal plane. -/
def lift₂ (u : E3 → ℂ) (q : E3) : E3 := gradIm u q + cross (coTangent u q) (gradRe u q)

/-- The function `u` vanishes transversely on the web at `q`. -/
structure IsTransverse (K : Web) (u : E3 → ℂ) (q : E3) : Prop where
  /-- It is smooth near the point. -/
  smooth : SmoothNear u q
  /-- It vanishes on the web near the point. -/
  zero : ∀ᶠ y in 𝓝 q, y ∈ K.carrier → u y = 0
  /-- Its derivative is surjective. -/
  surj : Function.Surjective (fderiv ℝ u q)

theorem fderiv_re {u : E3 → ℂ} {q : E3} (h : DifferentiableAt ℝ u q) (v : E3) :
    fderiv ℝ (fun y => (u y).re) q v = (fderiv ℝ u q v).re ∧
      fderiv ℝ (fun y => (u y).im) q v = (fderiv ℝ u q v).im :=
  ⟨DFunLike.congr_fun (reCLM.hasFDerivAt.comp q h.hasFDerivAt).fderiv v,
    DFunLike.congr_fun (imCLM.hasFDerivAt.comp q h.hasFDerivAt).fderiv v⟩

namespace IsTransverse

variable {u : E3 → ℂ} {q : E3}

theorem cross_ne_zero (h : IsTransverse K u q) : cross (gradRe u q) (gradIm u q) ≠ 0 := by
  obtain ⟨v, hv⟩ := h.surj 1
  obtain ⟨w, hw⟩ := h.surj I
  intro h0
  have hd := h.smooth.differentiableAt
  have e := inner_cross_cross (gradRe u q) (gradIm u q) v w
  rw [h0, inner_zero_left] at e
  simp [gradRe, gradIm, inner_gradVec, (fderiv_re hd v).1, (fderiv_re hd v).2, (fderiv_re hd w).1,
    (fderiv_re hd w).2, hv, hw] at e

theorem coTangent_props (h : IsTransverse K u q) :
    ⟪coTangent u q, coTangent u q⟫ = 1 ∧ ⟪gradRe u q, coTangent u q⟫ = 0 ∧
      ⟪gradIm u q, coTangent u q⟫ = 0 := by
  refine ⟨by rw [real_inner_self_eq_norm_sq, coTangent, norm_unit h.cross_ne_zero, one_pow],
    ?_, ?_⟩ <;> rw [coTangent, unit, inner_smul_right, real_inner_comm]
  · rw [inner_cross_left, mul_zero]
  · rw [inner_cross_right, mul_zero]

/-- The two lifts are normal and differ by the quarter turn. -/
theorem lift_props (h : IsTransverse K u q) :
    ⟪lift₁ u q, coTangent u q⟫ = 0 ∧ lift₂ u q = cross (coTangent u q) (lift₁ u q) ∧
      lift₁ u q ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := h.coTangent_props
  refine ⟨by rw [lift₁, inner_add_left, h2, inner_cross_right, add_zero], ?_, fun h0 => ?_⟩
  · rw [lift₁, lift₂, cross_add, cross_cross, h1, real_inner_comm (gradIm u q) (coTangent u q), h3]
    simp [add_comm]
  · have e : gradRe u q = -cross (gradIm u q) (coTangent u q) := eq_neg_of_add_eq_zero_left h0
    have hC := h.cross_ne_zero
    have hpos : 0 < ⟪coTangent u q, cross (gradRe u q) (gradIm u q)⟫ := by
      rw [coTangent, unit, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [map_inv₀, RCLike.conj_to_real]
      have := norm_pos_iff.2 hC
      positivity
    have e' : cross (gradIm u q) (coTangent u q) = -gradRe u q := by rw [e, neg_neg]
    rw [real_inner_comm, inner_cross_cycle, inner_cross_cycle, e', inner_neg_left,
      real_inner_self_eq_norm_sq] at hpos
    nlinarith [sq_nonneg ‖gradRe u q‖]

/-- The lift of the derivative has positive symmetric part on the normal plane. -/
theorem positive (h : IsTransverse K u q) {v : E3} (hv : ⟪v, coTangent u q⟫ = 0) (hv0 : v ≠ 0) :
    0 < ⟪gradRe u q, v⟫ * ⟪lift₁ u q, v⟫ + ⟪gradIm u q, v⟫ * ⟪lift₂ u q, v⟫ := by
  obtain ⟨h1, h2, h3⟩ := h.coTangent_props
  set g₁ := gradRe u q
  set g₂ := gradIm u q
  set T := coTangent u q with hT
  set D := ‖cross g₁ g₂‖ with hD
  have hDpos : 0 < D := norm_pos_iff.2 h.cross_ne_zero
  have hC : cross g₁ g₂ = D • T := by
    rw [hT, coTangent, unit, smul_smul, mul_inv_cancel₀ hDpos.ne', one_smul]
  -- express `v` through the two gradients
  have key : ⟪g₁, v⟫ * ⟪cross g₂ T, v⟫ + ⟪g₂, v⟫ * ⟪cross T g₁, v⟫ = D * ⟪v, v⟫ := by
    have c1 : cross g₂ T = D⁻¹ • (⟪g₂, g₂⟫ • g₁ - ⟪g₂, g₁⟫ • g₂) := by
      rw [← cross_cross, hC, (cross_smul _ _ _).2, smul_smul, inv_mul_cancel₀ hDpos.ne', one_smul]
    have c2 : cross T g₁ = D⁻¹ • (⟪g₁, g₁⟫ • g₂ - ⟪g₁, g₂⟫ • g₁) := by
      rw [cross_anticomm, ← neg_sub, ← cross_cross, hC, (cross_smul _ _ _).2, smul_neg, smul_smul,
        inv_mul_cancel₀ hDpos.ne', one_smul]
    have hlag : ⟪g₁, g₁⟫ * ⟪g₂, g₂⟫ - ⟪g₁, g₂⟫ * ⟪g₂, g₁⟫ = D ^ 2 := by
      rw [← inner_cross_cross, real_inner_self_eq_norm_sq]
    have hvv : D ^ 2 * ⟪v, v⟫ = ⟪g₂, g₂⟫ * ⟪g₁, v⟫ ^ 2 - 2 * ⟪g₁, g₂⟫ * ⟪g₁, v⟫ * ⟪g₂, v⟫ +
        ⟪g₁, g₁⟫ * ⟪g₂, v⟫ ^ 2 := by
      have e : cross (cross g₁ g₂) v = ⟪g₁, v⟫ • g₂ - ⟪g₂, v⟫ • g₁ := by
        rw [cross_anticomm, cross_cross, real_inner_comm v g₁, real_inner_comm v g₂]
        abel
      have e2 := congrArg (fun w => ⟪w, w⟫) e
      rw [inner_cross_cross, hC] at e2
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sub_left,
        inner_sub_right, h1, real_inner_comm v T, hv, real_inner_comm g₁ g₂] at e2
      linear_combination e2
    rw [c1, c2]
    simp only [inner_smul_left, RCLike.conj_to_real, inner_sub_left, real_inner_comm g₁ g₂]
    field_simp
    linear_combination -hvv
  have hvv : 0 < ⟪v, v⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hv0) 2
  rw [lift₁, lift₂, inner_add_left, inner_add_left]
  nlinarith [mul_self_nonneg ⟪g₁, v⟫, mul_self_nonneg ⟪g₂, v⟫, mul_pos hDpos hvv]

theorem gradRe_tangent (h : IsTransverse K u q) (F : EdgeFrame K) (hq : q ∈ F.chart.source)
    (hqK : q ∈ K.carrier) :
    ⟪gradRe u q, F.tangent q⟫ = 0 ∧ ⟪gradIm u q, F.tangent q⟫ = 0 := by
  have hd := h.smooth.differentiableAt
  have hh := F.curve_chart hq hqK
  have hc := F.hasDerivAt_curve (F.axis_mem_target hq hqK)
  have e : (fun t => u (F.curve t)) =ᶠ[𝓝 (F.chart q 0)] fun _ => (0 : ℂ) := by
    have hz : ∀ᶠ t in 𝓝 (F.chart q 0), F.curve t ∈ K.carrier → u (F.curve t) = 0 := by
      have ht : Tendsto F.curve (𝓝 (F.chart q 0)) (𝓝 q) := by
        simpa [hh] using hc.continuousAt.tendsto
      exact ht.eventually h.zero
    filter_upwards [hz, F.eventually_axis_mem hq hqK] with t ht htt using ht (F.curve_mem htt).2.1
  have h0 := ((show HasFDerivAt u _ (F.curve (F.chart q 0)) from hh.symm ▸ hd.hasFDerivAt)
    |>.comp_hasDerivAt _ hc).unique ((hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq e)
  rw [hh] at h0
  simp [EdgeFrame.tangent, unit, inner_smul_right, gradRe, gradIm, inner_gradVec,
    (fderiv_re hd _).1, (fderiv_re hd _).2, h0]

/-- The common kernel is the tangent line. -/
theorem exists_sign (h : IsTransverse K u q) (F : EdgeFrame K) (hq : q ∈ F.chart.source)
    (hqK : q ∈ K.carrier) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ coTangent u q = e • F.tangent q := by
  obtain ⟨g1, g2⟩ := h.gradRe_tangent F hq hqK
  obtain ⟨h1, -, -⟩ := h.coTangent_props
  have e0 : cross (F.tangent q) (cross (gradRe u q) (gradIm u q)) = 0 := by
    rw [cross_cross, real_inner_comm (gradRe u q), real_inner_comm (gradIm u q), g1, g2]
    simp
  have e1 : coTangent u q = ⟪coTangent u q, F.tangent q⟫ • F.tangent q := by
    have e2 : cross (F.tangent q) (coTangent u q) = 0 := by
      rw [coTangent, unit, (cross_smul _ _ _).2, e0, smul_zero]
    have := congrArg (cross (F.tangent q)) e2
    rw [cross_cross, F.inner_tangent_self hq, one_smul, real_inner_comm,
      show cross (F.tangent q) (0 : E3) = 0 by
        exact coord_ext fun k => by fin_cases k <;> simp [cross], sub_eq_zero] at this
    exact this.symm
  refine ⟨_, ?_, e1⟩
  have h2 := congrArg norm e1
  rw [norm_smul, F.norm_tangent hq, mul_one, Real.norm_eq_abs, coTangent,
    norm_unit h.cross_ne_zero] at h2
  exact (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).1 h2.symm

theorem smoothNear_lift (h : IsTransverse K u q) :
    SmoothNear (coTangent u) q ∧ SmoothNear (lift₁ u) q ∧ SmoothNear (lift₂ u) q := by
  obtain ⟨U, hU, hqU, hu⟩ := h.smooth.exists_contDiffOn
  have g1 : ∀ y ∈ U, ContDiffAt ℝ ∞ (gradRe u) y := fun y hy =>
    contDiffAt_gradVec hU (reCLM.contDiff.comp_contDiffOn hu) hy
  have g2 : ∀ y ∈ U, ContDiffAt ℝ ∞ (gradIm u) y := fun y hy =>
    contDiffAt_gradVec hU (imCLM.contDiff.comp_contDiffOn hu) hy
  have hne := (contDiffAt_cross (g1 q hqU) (g2 q hqU)).continuousAt.eventually_ne h.cross_ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [hU.mem_nhds hqU, hne] with y hy hy'
  · exact contDiffAt_unit (contDiffAt_cross (g1 y hy) (g2 y hy)) hy'
  · exact (g1 y hy).add
      (contDiffAt_cross (g2 y hy) (contDiffAt_unit (contDiffAt_cross (g1 y hy) (g2 y hy)) hy'))
  · exact (g2 y hy).add
      (contDiffAt_cross (contDiffAt_unit (contDiffAt_cross (g1 y hy) (g2 y hy)) hy') (g1 y hy))

end IsTransverse

/-- The coordinates of the normal field `V` in a frame, as a complex number. -/
def normalCoord (F : EdgeFrame K) (V : E3 → E3) (x : E3) : ℂ :=
  ⟨⟪V x, F.normal₁ (nearest K x)⟫, ⟪V x, F.normal₂ (nearest K x)⟫⟩

/-- The functions `w` and `u` agree near `a` up to a non-vanishing smooth factor and possibly a
conjugation. -/
def SameCoord (w u : E3 → ℂ) (a : E3) : Prop :=
  ∃ z : E3 → ℂ, SmoothNear z a ∧ z a ≠ 0 ∧
    ((∀ᶠ x in 𝓝 a, w x = z x * u x) ∨ ∀ᶠ x in 𝓝 a, w x = z x * conj (u x))

/-- If a field is spanned by two smooth normal vectors that differ by a quarter turn, then its
coordinates in a frame are a complex multiple of the spanning coefficients. -/
theorem exists_multiplier (F : EdgeFrame K) {a : E3} (ha : a ∈ F.chart.source)
    (haK : a ∈ K.carrier) {N₁ N₂ T : E3 → E3} (h₁ : SmoothNear N₁ a)
    (hT : ContinuousAt T a) (hne : N₁ a ≠ 0)
    (hN : ∀ᶠ q in 𝓝 a, q ∈ K.carrier → ⟪N₁ q, F.tangent q⟫ = 0 ∧ N₂ q = cross (T q) (N₁ q) ∧
      ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ T q = e • F.tangent q)
    {V : E3 → E3} {u : E3 → ℂ}
    (hV : ∀ᶠ x in 𝓝 a, V x = (u x).re • N₁ (nearest K x) + (u x).im • N₂ (nearest K x)) :
    SameCoord (normalCoord F V) u a := by
  obtain ⟨hπ, hnear⟩ := F.eventually_nearest ha haK
  have hπa : nearest K a = a := nearest_eq_self haK
  obtain ⟨-, -, e, he, hTe⟩ := hN.self_of_nhds haK
  -- the sign is constant
  have hsign : ∀ᶠ q in 𝓝 a, q ∈ K.carrier → T q = e • F.tangent q := by
    have hcont : ContinuousAt (fun q => ⟪T q, F.tangent q⟫) a :=
      hT.inner (F.contDiffAt_tangent ha).continuousAt
    have hval : ⟪T a, F.tangent a⟫ = e := by
      rw [hTe, inner_smul_left, F.inner_tangent_self ha]; simp
    filter_upwards [hN, hcont (Metric.ball_mem_nhds _ one_pos),
      F.chart.open_source.mem_nhds ha] with q hq hd hqs hqK
    obtain ⟨-, -, e', he', hTe'⟩ := hq hqK
    suffices e' = e by rw [hTe', this]
    simp only [mem_preimage, Metric.mem_ball, hval, hTe', inner_smul_left,
      F.inner_tangent_self hqs, RCLike.conj_to_real, mul_one, Real.dist_eq] at hd
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | rfl | norm_num at hd
  let z : E3 → ℂ := fun x => ⟨⟪N₁ (nearest K x), F.normal₁ (nearest K x)⟫,
    ⟪N₁ (nearest K x), F.normal₂ (nearest K x)⟫⟩
  have hzs : SmoothNear z a := by
    have hN₁ : SmoothNear (fun x => N₁ (nearest K x)) a :=
      SmoothNear.comp (by rwa [hπa]) hπ
    have hm₁ : SmoothNear (fun x => F.normal₁ (nearest K x)) a := by
      refine SmoothNear.comp ?_ hπ
      rw [hπa]
      filter_upwards [F.chart.open_source.mem_nhds ha] with y hy using F.contDiffAt_normal₁ hy
    have hm₂ : SmoothNear (fun x => F.normal₂ (nearest K x)) a := by
      refine SmoothNear.comp ?_ hπ
      rw [hπa]
      filter_upwards [F.chart.open_source.mem_nhds ha] with y hy using F.contDiffAt_normal₂ hy
    filter_upwards [hN₁, hm₁, hm₂] with y h1 h2 h3
    exact equivRealProdCLM.symm.contDiff.contDiffAt.comp y ((h1.inner ℝ h2).prodMk (h1.inner ℝ h3))
  have hperp : ∀ᶠ x in 𝓝 a, ⟪N₁ (nearest K x), F.tangent (nearest K x)⟫ = 0 ∧
      N₂ (nearest K x) = e • cross (F.tangent (nearest K x)) (N₁ (nearest K x)) ∧
      nearest K x ∈ F.chart.source ∧
      V x = (u x).re • N₁ (nearest K x) + (u x).im • N₂ (nearest K x) := by
    have ht : Tendsto (nearest K) (𝓝 a) (𝓝 a) := tendsto_nearest haK
    filter_upwards [hnear, hV, ht hN, ht hsign] with x hx hVx hq hs
    obtain ⟨p1, p2, -⟩ := hq hx.2.1
    refine ⟨p1, ?_, hx.1, hVx⟩
    rw [p2, hs hx.2.1, (cross_smul _ _ _).1]
  have hza : z a ≠ 0 := by
    intro h0
    have h := F.eq_frame ha (N₁ a)
    have r1 := congrArg Complex.re h0
    have r2 := congrArg Complex.im h0
    have r0 := hperp.self_of_nhds.1
    simp only [z, hπa, Complex.zero_re, Complex.zero_im] at r1 r2 r0
    rw [r1, r2, r0] at h
    exact hne (by simpa using h)
  have main : ∀ᶠ x in 𝓝 a, normalCoord F V x =
      z x * ((u x).re + e * ((u x).im * I)) := by
    filter_upwards [hperp] with x ⟨p1, p2, ps, pV⟩
    set b := nearest K x with hb
    have hturn1 : ⟪cross (F.tangent b) (N₁ b), F.normal₁ b⟫ = -⟪N₁ b, F.normal₂ b⟫ := by
      rw [inner_cross_cycle, cross_anticomm, inner_neg_left,
        show cross (F.tangent b) (F.normal₁ b) = F.normal₂ b from rfl, real_inner_comm]
    have hturn2 : ⟪cross (F.tangent b) (N₁ b), F.normal₂ b⟫ = ⟪N₁ b, F.normal₁ b⟫ := by
      rw [inner_cross_cycle, F.cross_normal₂_tangent ps, real_inner_comm]
    refine Complex.ext ?_ ?_ <;>
      simp [normalCoord, z, ← hb, pV, p2, inner_add_left, inner_smul_left, hturn1, hturn2] <;> ring
  refine ⟨z, hzs, hza, ?_⟩
  rcases he with rfl | rfl
  · refine Or.inl (main.mono fun x hx => ?_)
    rw [hx]
    simp [Complex.re_add_im]
  · refine Or.inr (main.mono fun x hx => ?_)
    rw [hx]
    congr 1
    apply Complex.ext <;> simp

end GaugeAnalysis.WebAtlas

end
