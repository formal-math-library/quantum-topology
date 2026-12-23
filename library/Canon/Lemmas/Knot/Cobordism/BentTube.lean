/-
A tube between two circles at the same end: a cobordism from the empty link to two circles.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Cobordism.Cap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The bent tube

The bent tube is the surface `(θ, τ) ↦ ((2 + h τ) (cos θ, sin θ, 0), 1 / 2 + τ ^ 2 / 4)`, where `h`
is odd, is the identity for `τ ^ 2 < 1 / 4` and is the sign of `τ` for `9 / 25 ≤ τ ^ 2`.  It is a
link cobordism from the empty link to two concentric circles with opposite orientations: one
annulus, both of whose boundary circles are at the top.

## Main definitions and results

* `Knot.bentTube`: the cobordism.
* `Knot.bentTube_component`: each component of its surface is an annulus with a point at height
  `1`, and none has a point at height `0`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot

namespace BentTube

/-- The weight that bends the identity into the sign. -/
def weight (τ : ℝ) : ℝ := Real.smoothTransition ((τ ^ 2 - 1 / 4) / (11 / 100))

/-- The square of the factor by which `τ` is divided. -/
def denom (τ : ℝ) : ℝ := 1 - weight τ + weight τ * τ ^ 2

/-- The offset `h` of the radius: `τ` near zero, the sign of `τ` away from it. -/
def offset (τ : ℝ) : ℝ := τ / Real.sqrt (denom τ)

/-- The weight vanishes for `τ ^ 2 ≤ 1 / 4`. -/
theorem weight_eq_zero {τ : ℝ} (h : τ ^ 2 ≤ 1 / 4) : weight τ = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- The weight is one for `9 / 25 ≤ τ ^ 2`. -/
theorem weight_eq_one {τ : ℝ} (h : 9 / 25 ≤ τ ^ 2) : weight τ = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).2 (by linarith))

/-- The divisor under the root is positive. -/
theorem denom_pos (τ : ℝ) : 0 < denom τ := by
  rcases le_or_gt (τ ^ 2) (1 / 4) with h | h
  · simp [denom, weight_eq_zero h]
  · have h0 : 0 ≤ weight τ := Real.smoothTransition.nonneg _
    have h1 : weight τ ≤ 1 := Real.smoothTransition.le_one _
    unfold denom
    nlinarith

/-- The divisor is at least `τ ^ 2`. -/
theorem sq_le_denom (τ : ℝ) : τ ^ 2 ≤ denom τ := by
  rcases le_or_gt (9 / 25) (τ ^ 2) with h | h
  · simp [denom, weight_eq_one h]
  · have h1 : weight τ ≤ 1 := Real.smoothTransition.le_one _
    have : denom τ - τ ^ 2 = (1 - weight τ) * (1 - τ ^ 2) := by
      unfold denom
      ring
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 1 - τ ^ 2 by linarith)]

/-- The offset is smooth. -/
theorem contDiff_offset : ContDiff ℝ ∞ offset := by
  have hw : ContDiff ℝ ∞ weight := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hd : ContDiff ℝ ∞ denom := by
    unfold denom
    fun_prop
  exact contDiff_id.div (hd.sqrt fun τ => (denom_pos τ).ne') fun τ =>
    (Real.sqrt_pos.2 (denom_pos τ)).ne'

/-- The offset is `τ` for `τ ^ 2 ≤ 1 / 4`. -/
theorem offset_of_sq_le {τ : ℝ} (h : τ ^ 2 ≤ 1 / 4) : offset τ = τ := by
  simp [offset, denom, weight_eq_zero h]

/-- The offset is the sign of `τ` for `9 / 25 ≤ τ ^ 2`. -/
theorem offset_of_le_sq {τ : ℝ} (h : 9 / 25 ≤ τ ^ 2) : offset τ = if 0 ≤ τ then 1 else -1 := by
  have he : offset τ = τ / |τ| := by
    simp [offset, denom, weight_eq_one h, Real.sqrt_sq_eq_abs]
  split_ifs with h0
  · have : τ ≠ 0 := fun e => by norm_num [e] at h
    rw [he, abs_of_nonneg h0, div_self this]
  · have : τ ≠ 0 := fun e => by norm_num [e] at h
    rw [he, abs_of_neg (not_le.1 h0), div_neg, div_self this]

/-- The offset lies between `-1` and `1`. -/
theorem offset_mem (τ : ℝ) : offset τ ∈ Icc (-1 : ℝ) 1 := by
  have hd := Real.sqrt_pos.2 (denom_pos τ)
  have h : |τ| ≤ Real.sqrt (denom τ) := Real.abs_le_sqrt (sq_le_denom τ)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_iff₀ hd).2 (by linarith)⟩

/-- The offset has the sign of `τ`. -/
theorem offset_nonneg_iff (τ : ℝ) : 0 ≤ offset τ ↔ 0 ≤ τ :=
  ⟨fun h => by
    have := mul_nonneg h (Real.sqrt_pos.2 (denom_pos τ)).le
    rwa [offset, div_mul_cancel₀ _ (Real.sqrt_pos.2 (denom_pos τ)).ne'] at this,
    fun h => div_nonneg h (Real.sqrt_nonneg _)⟩

/-- The radius `2 + h τ` is positive. -/
theorem radius_pos (τ : ℝ) : 0 < 2 + offset τ := by linarith [(offset_mem τ).1]

/-! ### The map of the tube -/

/-- The point of the tube at the parameter `τ` and the point `z` of the circle. -/
def point (k : ℝ × Circle) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  ((2 + offset k.1) • !₂[(k.2 : ℂ).re, (k.2 : ℂ).im, 0], 1 / 2 + k.1 ^ 2 / 4)

/-- The parametrisation of the tube is continuous. -/
theorem continuous_point : Continuous point := by
  have h := contDiff_offset.continuous
  unfold point
  fun_prop

/-- The tube in the angle and the height parameter. -/
theorem point_exp (θ τ : ℝ) :
    point (τ, Circle.exp θ) = ((2 + offset τ) • unknotCurve θ, 1 / 2 + τ ^ 2 / 4) := by
  simp [point, unknotCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The distance from the axis is `2 + h τ`. -/
theorem norm_sq_point (k : ℝ × Circle) :
    (point k).1 0 ^ 2 + (point k).1 1 ^ 2 = (2 + offset k.1) ^ 2 := by
  have h : (k.2 : ℂ).re ^ 2 + (k.2 : ℂ).im ^ 2 = 1 := by
    have := k.2.normSq_coe
    rw [Complex.normSq_apply] at this
    linarith
  simp [point]
  linear_combination (2 + offset k.1) ^ 2 * h

/-- The parametrisation of the tube is injective. -/
theorem point_injective : Function.Injective point := by
  intro k k' h
  have hR : 2 + offset k.1 = 2 + offset k'.1 := by
    have := norm_sq_point k
    rw [h, norm_sq_point] at this
    exact ((pow_left_inj₀ (radius_pos _).le (radius_pos _).le two_ne_zero).1 this.symm)
  have hsq : k.1 ^ 2 = k'.1 ^ 2 := by
    have := congrArg Prod.snd h
    simp only [point] at this
    linarith
  have hτ : k.1 = k'.1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    · have ho : offset k.1 = offset k'.1 := by linarith
      have h1 := offset_nonneg_iff k.1
      rw [ho, offset_nonneg_iff] at h1
      by_cases h0 : 0 ≤ k'.1
      · have := h1.1 h0
        linarith
      · exfalso
        exact h0 (h1.2 (by linarith [not_le.1 h0]))
  refine Prod.ext hτ (Subtype.ext (Complex.ext ?_ ?_))
  · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0) h
    simp [point, ← hR] at this
    exact this.resolve_right (radius_pos _).ne'
  · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1) h
    simp [point, ← hR] at this
    exact this.resolve_right (radius_pos _).ne'

/-! ### Parametrized pieces -/

/-- The chart `(θ, τ) ↦ point (τ, exp θ)`. -/
def chartMap (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  ((2 + offset q.2) • unknotCurve q.1, 1 / 2 + q.2 ^ 2 / 4)

/-- The chart of the tube is its parametrisation at the exponential of the angle. -/
theorem chartMap_eq (q : ℝ × ℝ) : chartMap q = point (q.2, Circle.exp q.1) :=
  (point_exp q.1 q.2).symm

/-- The chart of the tube is smooth. -/
theorem contDiff_chartMap : ContDiff ℝ ∞ chartMap := by
  have := contDiff_offset
  have := contDiff_unknotCurve
  unfold chartMap
  fun_prop

/-- The derivative of the chart along the angle. -/
theorem fderiv_chartMap_one_zero (q : ℝ × ℝ) :
    fderiv ℝ chartMap q (1, 0) = ((2 + offset q.2) • deriv unknotCurve q.1, 0) := by
  obtain ⟨θ, τ⟩ := q
  have hφ := ((contDiff_chartMap.differentiable (by simp)) (θ, τ)).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => (s, τ)) ((1 : ℝ), (0 : ℝ)) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ τ)
  have h2 : HasDerivAt (fun s => chartMap (s, τ))
      ((2 + offset τ) • deriv unknotCurve θ, (0 : ℝ)) θ :=
    ((contDiff_unknotCurve.differentiable (by simp) θ).hasDerivAt.const_smul (2 + offset τ)).prodMk
      (hasDerivAt_const θ (1 / 2 + τ ^ 2 / 4))
  have h1 : HasDerivAt (fun s => chartMap (s, τ)) (fderiv ℝ chartMap (θ, τ) (1, 0)) θ :=
    HasFDerivAt.comp_hasDerivAt (l := chartMap) (f := fun s : ℝ => (s, τ)) θ hφ hγ
  exact h1.unique h2

/-- The derivative of the chart along the height parameter. -/
theorem fderiv_chartMap_zero_one (q : ℝ × ℝ) :
    fderiv ℝ chartMap q (0, 1) = (deriv offset q.2 • unknotCurve q.1, q.2 / 2) := by
  obtain ⟨θ, τ⟩ := q
  have hφ := ((contDiff_chartMap.differentiable (by simp)) (θ, τ)).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => (θ, s)) ((0 : ℝ), (1 : ℝ)) τ :=
    (hasDerivAt_const τ θ).prodMk (hasDerivAt_id τ)
  have h2 : HasDerivAt (fun s => (2 + offset s) • unknotCurve θ)
      (deriv offset τ • unknotCurve θ) τ :=
    ((contDiff_offset.differentiable (by simp) τ).hasDerivAt.const_add 2).smul_const
      (unknotCurve θ)
  refine (hφ.comp_hasDerivAt τ hγ).unique (HasDerivAt.prodMk h2 ?_)
  have h := ((((hasDerivAt_id' τ).pow 2)).div_const 4).const_add (1 / 2)
  convert h using 1
  norm_num
  ring

/-- The pair of fields of forms that orients the tube. -/
def coframe (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if p.2 ≤ 27 / 50 then
    ((innerSL ℝ (quarterTurn p.1)).coprod (0 : ℝ →L[ℝ] ℝ),
      (innerSL ℝ p.1).coprod (0 : ℝ →L[ℝ] ℝ))
  else collarCoframe ((if 4 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 then (1 : ℝ) else -1) • quarterTurn p.1)

/-- The outer half of the tube is that of nonnegative parameters. -/
theorem outer_iff (k : ℝ × Circle) :
    4 ≤ (point k).1 0 ^ 2 + (point k).1 1 ^ 2 ↔ 0 ≤ k.1 := by
  rw [norm_sq_point, ← offset_nonneg_iff]
  constructor <;> intro h <;> nlinarith [radius_pos k.1]

/-- The unit circle and its quarter turn are orthonormal. -/
theorem inner_unknotCurve (θ : ℝ) :
    ‖unknotCurve θ‖ = 1 ∧ ‖quarterTurn (unknotCurve θ)‖ = 1 ∧
    inner ℝ (quarterTurn (unknotCurve θ)) (unknotCurve θ) = (0 : ℝ) ∧
    inner ℝ (unknotCurve θ) (quarterTurn (unknotCurve θ)) = (0 : ℝ) := by
  have h := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [EuclideanSpace.norm_eq, unknotCurve, quarterTurn, PiLp.inner_apply,
      Fin.sum_univ_three] <;> linarith

/-- The forms are positive on the partial derivatives of the chart. -/
theorem wedge_pos (q : ℝ × ℝ) :
    0 < wedge (coframe (chartMap q)) (fderiv ℝ chartMap q (1, 0))
      (fderiv ℝ chartMap q (0, 1)) := by
  obtain ⟨θ, τ⟩ := q
  obtain ⟨n1, n2, i2, i3⟩ := inner_unknotCurve θ
  have hR := radius_pos τ
  have hout : 4 ≤ (chartMap (θ, τ)).1 0 ^ 2 + (chartMap (θ, τ)).1 1 ^ 2 ↔ 0 ≤ τ := by
    rw [chartMap_eq]
    exact outer_iff (τ, Circle.exp θ)
  rw [fderiv_chartMap_one_zero, fderiv_chartMap_zero_one, coframe, deriv_unknotCurve]
  simp only [hout]
  simp only [chartMap, quarterTurn_smul]
  split_ifs with ht hs
  · have hev : offset =ᶠ[𝓝 τ] id := by
      have hτ : τ ^ 2 < 1 / 4 := by linarith
      filter_upwards [(continuous_pow 2).continuousAt.eventually_lt continuousAt_const hτ]
        with s hs using offset_of_sq_le hs.le
    have hd : deriv offset τ = 1 := by rw [hev.deriv_eq, deriv_id]
    rw [hd]
    simp [wedge, n1, n2, i2, i3]
    positivity
  · have hτ : 0 < τ := by
      rcases hs.lt_or_eq with h | h
      · exact h
      · rw [← h] at ht
        norm_num at ht
    simp [wedge, collarCoframe, n2, i2]
    positivity
  · have hτ : 0 < -τ := by linarith [not_le.1 hs]
    simp [wedge, collarCoframe, n2, i2]
    nlinarith [mul_pos (mul_pos hR hR) hτ]

/-- Images of open sets in a bounded strip are cut out by open sets. -/
theorem exists_isOpen_image {O : Set (ℝ × Circle)} (hO : IsOpen O) {M : ℝ}
    (hM : 0 ≤ M) (hOM : O ⊆ Ioo (-M) M ×ˢ univ) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen U ∧ point '' O = range point ∩ U := by
  have hK : IsCompact ((Icc (-M) M ×ˢ (univ : Set Circle)) \ O) :=
    (isCompact_Icc.prod isCompact_univ).diff hO
  refine ⟨(point '' ((Icc (-M) M ×ˢ univ) \ O))ᶜ ∩ {p | p.2 < 1 / 2 + M ^ 2 / 4},
    (hK.image continuous_point).isClosed.isOpen_compl.inter
      (isOpen_lt continuous_snd continuous_const), ?_⟩
  ext p
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨h1, h2⟩ := (hOM hk).1
    refine ⟨mem_range_self k, ?_, ?_⟩
    · rintro ⟨k', hk', e⟩
      exact hk'.2 (point_injective e ▸ hk)
    · show 1 / 2 + k.1 ^ 2 / 4 < 1 / 2 + M ^ 2 / 4
      nlinarith
  · rintro ⟨⟨k, rfl⟩, h1, h2⟩
    have h2' : 1 / 2 + k.1 ^ 2 / 4 < 1 / 2 + M ^ 2 / 4 := h2
    refine ⟨k, not_not.1 fun hk => h1 ⟨k, ⟨⟨?_, mem_univ _⟩, hk⟩, rfl⟩, rfl⟩
    exact abs_le.1 (abs_le_of_sq_le_sq (by linarith) hM)

/-- The chart on a strip is a positive piece of the tube. -/
theorem isPositiveChart_chartMap (θ₀ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    IsPositiveChart (range point) coframe (Ioo (θ₀ - Real.pi) (θ₀ + Real.pi) ×ˢ Ioo (-M) M)
      chartMap := by
  refine ⟨isOpen_Ioo.prod isOpen_Ioo, contDiff_chartMap.contDiffOn, ?_, fun V hV hVo => ?_,
    fun q _ => wedge_pos q⟩
  · intro q hq q' hq' h
    rw [chartMap_eq, chartMap_eq] at h
    have h' := point_injective h
    refine Prod.ext ?_ (congrArg Prod.fst h')
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h')
    obtain ⟨a1, a2⟩ := hq.1
    obtain ⟨b1, b2⟩ := hq'.1
    have hm0 : m = 0 := by
      have l1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have l2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
      norm_cast at l1 l2
      omega
    simpa [hm0] using hm
  · have hopen : IsOpenMap fun q : ℝ × ℝ => (q.2, Circle.exp q.1) :=
      (IsOpenMap.id.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
        (Homeomorph.prodComm ℝ ℝ).isOpenMap
    obtain ⟨U, hU, he⟩ := exists_isOpen_image (hopen V hVo) hM
      (image_subset_iff.2 fun q hq => ⟨(hV hq).2, mem_univ _⟩)
    refine ⟨U, hU, ?_⟩
    rw [← he, image_image]
    exact image_congr fun q _ => chartMap_eq q

/-! ### The two circles -/

/-- The radius of a circle: `3` for the first, `1` for the second. -/
def circleRadius (i : Fin 2) : ℝ := ![3, 1] i

/-- The direction of a circle: the second one is run clockwise. -/
def circleSign (i : Fin 2) : ℝ := ![1, -1] i

/-- The two boundary circles of the tube. -/
def topCurve (i : Fin 2) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  circleRadius i • unknotCurve (circleSign i * s)

/-- The velocity of a boundary circle is its signed quarter turn. -/
theorem hasDerivAt_topCurve (i : Fin 2) (s : ℝ) :
    HasDerivAt (topCurve i) (circleSign i • quarterTurn (topCurve i s)) s := by
  have h : HasDerivAt (topCurve i)
      (circleRadius i • (circleSign i • deriv unknotCurve (circleSign i * s))) s := by
    have hm : HasDerivAt (fun s => circleSign i * s) (circleSign i) s := by
      simpa using (hasDerivAt_id s).const_mul (circleSign i)
    exact ((contDiff_unknotCurve.differentiable (by simp) _).hasDerivAt.scomp s hm).const_smul
      (circleRadius i)
  convert h using 1
  rw [topCurve, quarterTurn_smul, deriv_unknotCurve, smul_comm]

/-- The link of the two circles. -/
def topLink : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff topCurve
    (fun i => by
      unfold topCurve
      exact (contDiff_unknotCurve.comp (contDiff_const.mul contDiff_id)).const_smul _)
    (fun i s => by
      fin_cases i <;> simp [topCurve, circleSign, unknotCurve, mul_add,
        Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_sub_two_pi, Real.sin_sub_two_pi,
        ← sub_eq_add_neg])
    (fun i s => by
      rw [(hasDerivAt_topCurve i s).deriv]
      intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      fin_cases i <;> simp [topCurve, circleSign, circleRadius, quarterTurn, unknotCurve] at h0 h1
        <;> nlinarith [Real.sin_sq_add_cos_sq s])
    (fun i j s t h => by
      have hi : i = j := by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2) h
        fin_cases i <;> fin_cases j <;>
          simp [topCurve, circleSign, circleRadius, unknotCurve, mul_pow, ← mul_add] at h0 ⊢ <;>
            norm_num at h0
      subst hi
      refine ⟨rfl, ?_⟩
      have h' := smul_right_injective _
        (show circleRadius i ≠ 0 by fin_cases i <;> simp [circleRadius]) h
      obtain ⟨k, hk⟩ := unknotCurve_injective h'
      fin_cases i
      · exact ⟨k, by simpa [circleSign] using hk⟩
      · exact ⟨-k, by simp [circleSign] at hk; push_cast; linarith⟩)

/-- The parameter of the boundary circles at a height. -/
theorem topCurve_eq_point {t : ℝ} (ht : 3 / 5 ≤ t) (i : Fin 2) (s : ℝ) :
    (topCurve i s, t) = point (circleSign i * Real.sqrt (4 * t - 2),
      Circle.exp (circleSign i * s)) := by
  have hp : 0 < Real.sqrt (4 * t - 2) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (4 * t - 2) ^ 2 = 4 * t - 2 := Real.sq_sqrt (by linarith)
  have hs : circleSign i ^ 2 = 1 := by fin_cases i <;> simp [circleSign]
  have hb : 9 / 25 ≤ (circleSign i * Real.sqrt (4 * t - 2)) ^ 2 := by
    rw [mul_pow, hs, hsq]
    linarith
  rw [point_exp, offset_of_le_sq hb, mul_pow, hs, hsq]
  refine Prod.ext ?_ (by show t = _; ring)
  show topCurve i s = _
  fin_cases i
  · simp [topCurve, circleRadius, circleSign, hp.le]
    norm_num
  · simp [topCurve, circleRadius, circleSign, not_le.2 hp]
    norm_num

/-- The part of the tube in the slab is the image of a compact cylinder. -/
theorem range_point_inter_slab :
    range point ∩ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} =
      point '' (Icc (-Real.sqrt 2) (Real.sqrt 2) ×ˢ univ) := by
  ext p
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩
    have h' : 1 / 2 + k.1 ^ 2 / 4 ≤ 1 := h.2
    exact ⟨k, ⟨abs_le.1 (Real.abs_le_sqrt (by linarith)), mem_univ _⟩, rfl⟩
  · rintro ⟨k, ⟨hk, -⟩, rfl⟩
    have h2 : k.1 ^ 2 ≤ 2 := by
      rw [← sq_abs, ← Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hk) 2
    refine ⟨mem_range_self k, ?_, ?_⟩ <;> show _ ≤ _ <;> simp only [point] <;> nlinarith

end BentTube

open BentTube

/-- The bent tube: a link cobordism from the empty link to two concentric circles. -/
def bentTube : LinkCobordism (unlink 0) topLink where
  carrier := range point
  coframe := coframe
  exists_chart' := by
    rintro p ⟨⟨τ, z⟩, rfl⟩
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨_, _, isPositiveChart_chartMap θ (M := |τ| + 1)
      (by positivity), (θ, τ),
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        abs_lt.1 (lt_add_one |τ|)⟩, chartMap_eq _⟩
  isCompact' := by
    have he : range point ∩ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        point '' (Icc (-Real.sqrt 2) (Real.sqrt 2) ×ˢ univ) := range_point_inter_slab
    rw [he]
    exact (isCompact_Icc.prod isCompact_univ).image continuous_point
  bottom' := ⟨1 / 2, by norm_num, fun t ht =>
    ⟨fun x => ⟨fun ⟨k, hk⟩ => by
      have := congrArg Prod.snd hk
      simp only [point] at this
      nlinarith [sq_nonneg k.1],
      fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩
  top' := ⟨2 / 5, by norm_num, fun t ht => by
    have ht' : 3 / 5 ≤ t := by linarith
    refine ⟨fun x => ⟨?_, ?_⟩, fun i s => ?_⟩
    · rintro ⟨⟨τ, z⟩, hk⟩
      obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
      have h2 := congrArg Prod.snd hk
      simp only [point] at h2
      have habs : |τ| = Real.sqrt (4 * t - 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        congr 1
        linarith
      rcases le_or_gt 0 τ with h0 | h0
      · refine mem_iUnion.2 ⟨0, θ, ?_⟩
        have := topCurve_eq_point ht' 0 θ
        simp [circleSign, ← habs, abs_of_nonneg h0] at this
        exact congrArg Prod.fst (this.trans hk)
      · refine mem_iUnion.2 ⟨1, -θ, ?_⟩
        have := topCurve_eq_point ht' 1 (-θ)
        simp [circleSign, ← habs, abs_of_neg h0] at this
        exact congrArg Prod.fst (this.trans hk)
    · intro hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, (topCurve_eq_point ht' i s).symm⟩
    · show coframe (topCurve i s, t) = collarCoframe (deriv (topCurve i) s)
      rw [(hasDerivAt_topCurve i s).deriv, coframe, if_neg (not_le.2 (show (27 / 50 : ℝ) < _ by
        show 27 / 50 < t; linarith))]
      congr 2
      fin_cases i <;>
        (simp [topCurve, circleRadius, circleSign, unknotCurve, mul_pow, ← mul_add]; try norm_num)⟩

/-- Every component of the bent tube is an annulus with a point at height `1`, and none has a point
at height `0`. -/
theorem bentTube_component {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ bentTube.surface) :
    Nonempty (connectedComponentIn bentTube.surface p ≃ₜ Circle × unitInterval) ∧
      (∃ q ∈ connectedComponentIn bentTube.surface p, q.2 = 1) ∧
      ∀ q ∈ connectedComponentIn bentTube.surface p, q.2 ≠ 0 := by
  set K : Set (ℝ × Circle) := Icc (-Real.sqrt 2) (Real.sqrt 2) ×ˢ univ with hK
  have hS : bentTube.surface = point '' K := range_point_inter_slab
  have hle : -Real.sqrt 2 < Real.sqrt 2 := by
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  have hc : connectedComponentIn bentTube.surface p = point '' K := by
    rw [hS] at hp ⊢
    exact ((isPreconnected_Icc.prod isPreconnected_univ).image _
      continuous_point.continuousOn).connectedComponentIn hp
  rw [hc]
  refine ⟨?_, ⟨_, ⟨(Real.sqrt 2, 1), ⟨⟨hle.le, le_rfl⟩, mem_univ _⟩, rfl⟩, ?_⟩, ?_⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_univ)
    let e : K ≃ₜ point '' K :=
      ((continuous_point.comp continuous_subtype_val).isClosedEmbedding
        (point_injective.comp Subtype.val_injective)).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))
    exact ⟨e.symm.trans ((Homeomorph.Set.prod _ _).trans
      (((iccHomeoI _ _ hle).prodCongr (Homeomorph.Set.univ Circle)).trans
        (Homeomorph.prodComm _ _)))⟩
  · show 1 / 2 + Real.sqrt 2 ^ 2 / 4 = 1
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  · rintro q ⟨k, -, rfl⟩
    show 1 / 2 + k.1 ^ 2 / 4 ≠ 0
    positivity

end Knot
