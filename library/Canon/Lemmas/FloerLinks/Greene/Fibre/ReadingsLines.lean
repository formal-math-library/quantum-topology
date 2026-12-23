/-
Two great circles inside the second side and their linking with the circles of the fibres.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.Readings
import Canon.Lemmas.FloerLinks.Greene.Recognition.HandleCircleMap
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingSides

/-!
# Two great circles in the second side

The great circles `z = ∓ (3/4) i w` stay off the first side.  Their readings in the second side
are `(1, 0)` and `(1, 1)`, so two circle maps of the second side are dual to them; on the arms
these maps wind `(0, 1)` and `(-1, 1)`.  The coordinates `z ± (3/4) i w` wind `(-sa, -sa)` on the
first arm and `(0, -sb)` on the second, seen in the first side: the linking with the two circles.

## Main results

* `FloerLinks.Greene.Fibre.lineCircle_notMem_sideOne`: the two circles avoid the first side.
* `FloerLinks.Greene.Fibre.hasWinding_dualPhase_lineCircle`: the dual maps.
* `FloerLinks.Greene.Fibre.hasWinding_dualPhase_arms`: their windings on the arms.
* `FloerLinks.Greene.Fibre.hasWinding_lineReading_arms`: the linking table.
-/

open Set Function Surface Surface.PointPush Manifold3 Manifold3.TunnelOne
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene.Fibre

attribute [local instance] Knot.SphereTunnel.fact_finrank

open Knot.SphereTunnel (S3)

/-! ### The two circles -/

/-- The sign of the slope of the two circles. -/
def lineSign : Fin 2 → ℝ := ![-1, 1]

/-- The slopes `∓ (3/4) i`. -/
def lineSlope (i : Fin 2) : ℂ := ((lineSign i * (3 / 4) : ℝ) : ℂ) * Complex.I

/-- The sign of the slope squares to one. -/
theorem lineSign_sq (i : Fin 2) : lineSign i ^ 2 = 1 := by
  fin_cases i <;> simp [lineSign]

/-- The slope of either circle is not zero. -/
theorem lineSlope_ne_zero (i : Fin 2) : lineSlope i ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) Complex.I_ne_zero
  fin_cases i <;> simp [lineSign]

/-- The coordinates of a point of the circles. -/
theorem lineCircle_coords (i : Fin 2) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ^ 2 = 16 / 25 ∧
      (lineCircle (lineSlope i) 0 t).1 1 = lineSign i * (3 / 4) * c * Real.cos t ∧
      (lineCircle (lineSlope i) 0 t).1 2 = c * Real.cos t ∧
      (lineCircle (lineSlope i) 0 t).1 3 = c * Real.sin t := by
  set y := lineCircle (lineSlope i) 0 t with hy
  obtain ⟨c, hc, hw, hz⟩ := coords_linePoint (lineSlope i) (t, 0)
  rw [smul_zero, lineCoord, sub_eq_zero, hw] at hz
  have e2 := congrArg Complex.re hw
  have e3 := congrArg Complex.im hw
  have e0 := congrArg Complex.re hz
  have e1 := congrArg Complex.im hz
  have hA : (lineSlope i).re = 0 ∧ (lineSlope i).im = lineSign i * (3 / 4) := by simp [lineSlope]
  simp [Knot.SphereTube.wCoord, Knot.SphereTube.zCoord, hA, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at e0 e1 e2 e3
  have hsum := EuclideanSpace.real_norm_sq_eq y.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at hsum
  have ye : y.1 = linePoint (lineSlope i) (t, 0) := rfl
  rw [ye] at hsum ⊢
  refine ⟨c, hc, ?_, by rw [e1]; ring, e2, e3⟩
  rw [e0, e1, e2, e3] at hsum
  linear_combination (-16 / 25 : ℝ) * hsum -
    9 / 25 * c ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) * lineSign_sq i -
    c ^ 2 * Real.sin_sq_add_cos_sq t

/-- **The two circles avoid the first side.** -/
theorem lineCircle_notMem_sideOne (i : Fin 2) (t : ℝ) :
    lineCircle (lineSlope i) 0 t ∉ sideOne := by
  obtain ⟨c, hc, hc2, e1, e2, e3⟩ := lineCircle_coords i t
  rintro (hT | ⟨q, hq, he⟩)
  · have h := (mem_closedTube_iff _).1 hT
    rw [e2, e3] at h
    nlinarith [Real.sin_sq_add_cos_sq t]
  · obtain ⟨-, ⟨b1, b3⟩, -⟩ := oneTunnelChart_bounds hq
    rw [he, e1, e2, e3] at b1
    rw [he, e2, e3] at b3
    simp only [mul_pow, lineSign_sq, hc2] at b1 b3
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- The two circles lie in the second side. -/
theorem lineCircle_mem_sideTwo (i : Fin 2) (t : ℝ) : lineCircle (lineSlope i) 0 t ∈ sideTwo :=
  subset_closure (lineCircle_notMem_sideOne i t)

/-- A point of the first side is off the two circles. -/
theorem notMem_carrier_of_mem_sideOne (i : Fin 2) {y : S3} (hy : y ∈ sideOne) :
    y ∉ (lineCircle (lineSlope i)).carrier := fun h => by
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
  rw [Subsingleton.elim j 0] at hy
  exact lineCircle_notMem_sideOne i t hy

/-- The two circles, as curves of the second side. -/
def lineCurve (i : Fin 2) : C(ℝ, sideTwo) :=
  ⟨fun t => ⟨lineCircle (lineSlope i) 0 t, lineCircle_mem_sideTwo i t⟩,
    ((lineCircle (lineSlope i)).contMDiff 0).continuous.subtype_mk _⟩

/-! ### The dual maps of the second side -/

/-- The quotient of the two directions, and the direction from `1`. -/
def dualPhase : Fin 2 → C(sideTwo, Circle) :=
  ![(⟨fun z => phaseZero z ^ (1 : ℤ) * phaseOne z ^ (-1 : ℤ), by fun_prop⟩ :
    C(↥twicePuncturedPlane, Circle)).comp outerMap, phaseOne.comp outerMap]

/-- The windings of the dual maps from the two phases. -/
theorem hasWinding_dualPhase {γ : C(ℝ, sideTwo)} {d₀ d₁ : ℤ}
    (h₀ : HasWinding (fun t => phaseZero (outerMap (γ t))) d₀)
    (h₁ : HasWinding (fun t => phaseOne (outerMap (γ t))) d₁) :
    HasWinding (fun t => dualPhase 0 (γ t)) (d₀ - d₁) ∧
      HasWinding (fun t => dualPhase 1 (γ t)) d₁ := by
  refine ⟨?_, h₁⟩
  have h := h₀.zpow_mul_zpow h₁ 1 (-1)
  rw [show 1 * d₀ + -1 * d₁ = d₀ - d₁ by ring] at h
  exact h

/-- The readings of the two circles in the second side. -/
theorem hasWinding_lineCurve (i : Fin 2) :
    HasWinding (fun t => phaseZero (outerMap (lineCurve i t))) 1 ∧
      HasWinding (fun t => phaseOne (outerMap (lineCurve i t))) (if i = 0 then 0 else 1) := by
  obtain ⟨hs, hlo, hhi⟩ := side_spec
  have hval : ∀ t, ∃ c : ℝ, c ^ 2 = 16 / 25 ∧ 0 < c ∧ (outerMap (lineCurve i t) : ℂ) =
      ((1 + lineSign i * (3 / 4) * c * Real.cos t * side : ℝ) : ℂ) *
        Complex.exp (t * Complex.I) := fun t => by
    obtain ⟨c, hc, hc2, e1, e2, e3⟩ := lineCircle_coords i t
    refine ⟨c, hc2, hc, ?_⟩
    show outerValue (lineCircle (lineSlope i) 0 t) = _
    rw [outerValue, e1, e2, e3,
      show (c * Real.cos t) ^ 2 + (c * Real.sin t) ^ 2 = c ^ 2 by
        linear_combination c ^ 2 * Real.sin_sq_add_cos_sq t, Real.sqrt_sq hc.le,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    field_simp
  obtain ⟨c₀, q₀, p₀, e₀⟩ := hval 0
  obtain ⟨c₁, q₁, p₁, e₁⟩ := hval π
  have r₀ : (outerMap (lineCurve i 0) : ℂ).re = 1 + lineSign i * (3 / 4) * c₀ * side := by
    simp [e₀]
  have r₁ : (outerMap (lineCurve i π) : ℂ).re = -(1 - lineSign i * (3 / 4) * c₁ * side) := by
    simp [e₁, Complex.exp_pi_mul_I]
    ring
  have b₀ : 3 / 4 * c₀ * side < 1 := by nlinarith
  have b₁ : 3 / 4 * c₁ * side < 1 := by nlinarith
  have m₀ : 0 < 3 / 4 * c₀ * side := mul_pos (mul_pos (by norm_num) p₀) (by linarith)
  have m₁ : 0 < 3 / 4 * c₁ * side := mul_pos (mul_pos (by norm_num) p₁) (by linarith)
  refine hasWinding_phases outerMap (lineCurve i) (fun t => Subtype.ext ?_) (s := 1) (.inl rfl)
    (fun t => ?_) ?_ ?_
  · exact (lineCircle (lineSlope i)).periodic 0 t
  · obtain ⟨c, q, p, e⟩ := hval t
    refine ⟨1 + lineSign i * (3 / 4) * c * Real.cos t * side, ?_, ?_⟩
    · have hb : |lineSign i * (3 / 4) * c * Real.cos t * side| < 1 := by
        refine abs_lt_of_sq_lt_sq ?_ zero_le_one
        simp only [mul_pow, lineSign_sq, q, hs]
        nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
      linarith [(abs_lt.1 hb).1]
    · rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      simp
  · refine .inl ⟨?_, ?_, rfl⟩ <;> obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [r₀, r₁, lineSign]; linarith
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · refine .inr (.inr ⟨mul_pos_of_neg_of_neg ?_ ?_, by simp⟩) <;>
        simp [r₀, r₁, lineSign] <;> linarith
    · refine .inl ⟨?_, ?_, by simp⟩ <;> simp [r₀, r₁, lineSign] <;> linarith

/-- **The dual maps of the second side.** -/
theorem hasWinding_dualPhase_lineCircle (i l : Fin 2) :
    HasWinding (fun t => dualPhase i (lineCurve l t)) (if i = l then 1 else 0) := by
  obtain ⟨h₀, h₁⟩ := hasWinding_lineCurve l
  obtain ⟨d₀, d₁⟩ := hasWinding_dualPhase h₀ h₁
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  all_goals simp at d₀ d₁ ⊢
  exacts [d₀, d₀, d₁, d₁]

variable {sa sb : ℤ}

/-- **The dual maps on the arms.** -/
theorem hasWinding_dualPhase_arms (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1)
    (A B : C(ℝ, sideTwo)) (hA : ∀ t, (A t : S3) = exteriorMap (armA sa t))
    (hB : ∀ t, (B t : S3) = exteriorMap (armB sb t)) (i : Fin 2) :
    HasWinding (fun t => dualPhase i (A t)) (![0, 1] i) ∧
      HasWinding (fun t => dualPhase i (B t)) (![-1, 1] i) := by
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := hasWinding_arms_two ha hb A B hA hB
  fin_cases i
  · exact ⟨(hasWinding_dualPhase a₀ a₁).1, (hasWinding_dualPhase b₀ b₁).1⟩
  · exact ⟨(hasWinding_dualPhase a₀ a₁).2, (hasWinding_dualPhase b₀ b₁).2⟩

/-! ### The linking table -/

/-- The direction of `z ± (3/4) i w` on the first side. -/
def lineReading (i : Fin 2) : C(sideOne, Circle) :=
  (lineAngle (lineSlope i)).comp
    ⟨fun y => ⟨y, notMem_carrier_of_mem_sideOne i y.2⟩, by fun_prop⟩

/-- The winding of the direction along a curve crossing twice. -/
theorem hasWinding_lineReading (i : Fin 2) (γ : C(ℝ, sideOne)) (hp : Periodic γ (2 * π)) {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (him : ∀ t, ∃ κ : ℝ, 0 < κ ∧
      (lineCoord (lineSlope i) (γ t).1.1).re = κ * (s * Real.sin t)) {d : ℤ}
    (hd : (lineCoord (lineSlope i) (γ 0).1.1).im < 0 ∧
        0 < (lineCoord (lineSlope i) (γ π).1.1).im ∧ d = s ∨
      0 < (lineCoord (lineSlope i) (γ 0).1.1).im ∧
        (lineCoord (lineSlope i) (γ π).1.1).im < 0 ∧ d = -s ∨
      0 < (lineCoord (lineSlope i) (γ 0).1.1).im * (lineCoord (lineSlope i) (γ π).1.1).im ∧
        d = 0) :
    HasWinding (fun t => lineReading i (γ t)) d := by
  have hne : ∀ t, lineCoord (lineSlope i) (γ t).1.1 ≠ 0 := fun t h =>
    notMem_carrier_of_mem_sideOne i (γ t).2 ((mem_carrier_lineCircle_iff _ _).2 h)
  have hc : Continuous fun t => lineCoord (lineSlope i) (γ t).1.1 :=
    (Knot.SphereTube.differentiable_zCoord.continuous.sub
      (continuous_const.mul Knot.SphereTube.differentiable_wCoord.continuous)).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous))
  obtain ⟨L, hL, hLe, hL2⟩ := hasWinding_unit_of_crossing
    (f := fun t => Complex.I * lineCoord (lineSlope i) (γ t).1.1) (continuous_const.mul hc)
    (fun t => by
      show Complex.I * lineCoord _ (γ (t + 2 * π)).1.1 = _
      rw [hp t])
    (fun t => mul_ne_zero Complex.I_ne_zero (hne t)) hs (fun t => by simpa using him t)
    (d := d) (by simpa using hd)
  refine ⟨fun t => L t - π / 2, hL.sub continuous_const, fun t => Subtype.ext ?_, by
    simp only [hL2]; ring⟩
  have e := congrArg Subtype.val (hLe t)
  show (Circle.exp (L t - π / 2) : ℂ) =
    (‖lineCoord (lineSlope i) (γ t).1.1‖ : ℂ)⁻¹ * lineCoord (lineSlope i) (γ t).1.1
  rw [Circle.exp_sub, Circle.coe_div, e]
  simp only [unit, norm_mul, Complex.norm_I, one_mul, Circle.coe_exp]
  rw [show ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 by push_cast; rfl, Complex.exp_pi_div_two_mul_I]
  have : (‖lineCoord (lineSlope i) (γ t).1.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t))
  field_simp

/-- The circle of the surface, as a curve of the first side. -/
def circleCurve : C(ℝ, sideOne) :=
  ⟨fun t => ⟨circleKnot 0 t, (circleKnot_mem t).1⟩,
    (circleKnot.contMDiff 0).continuous.subtype_mk _⟩

/-- The loop through the tunnel, as a curve of the first side. -/
def tunnelCurve : C(ℝ, sideOne) :=
  ⟨fun t => ⟨⟨innerLoopVec t, innerLoopVec_mem t⟩, innerLoop_mem_sideOne t⟩,
    (continuous_innerLoopVec.subtype_mk _).subtype_mk _⟩

/-- The circle of the surface has period `2 * π`. -/
theorem periodic_circleCurve : Periodic circleCurve (2 * π) := fun t =>
  Subtype.ext (circleKnot.periodic 0 t)

/-- The loop through the tunnel has period `2 * π`. -/
theorem periodic_tunnelCurve : Periodic tunnelCurve (2 * π) := fun t =>
  Subtype.ext (Subtype.ext (by simp [tunnelCurve, innerLoopVec]))

/-- The windings of the first side on its two loops. -/
theorem hasWinding_loops_one :
    (HasWinding (fun t => phaseZero (innerMap (circleCurve t))) 1 ∧
        HasWinding (fun t => phaseOne (innerMap (circleCurve t))) 0) ∧
      HasWinding (fun t => phaseZero (innerMap (tunnelCurve t))) 0 ∧
        HasWinding (fun t => phaseOne (innerMap (tunnelCurve t))) 1 := by
  obtain ⟨hs, hlo, hhi⟩ := side_spec
  obtain ⟨-, hst⟩ := stretch_spec side
  constructor
  · have he : ∀ t, (innerMap (circleCurve t) : ℂ) =
        (1 / 2 + 3 / 2 * Complex.exp (((-t : ℝ) : ℂ) * Complex.I))⁻¹ := fun t =>
      innerMap_circleKnot t _
    have e₀ : (innerMap (circleCurve 0) : ℂ).re = 1 / 2 := by norm_num [he]
    have e₁ : (innerMap (circleCurve π) : ℂ).re = -1 := by
      rw [he, show ((-π : ℝ) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    refine hasWinding_phases innerMap circleCurve periodic_circleCurve (s := 1) (.inl rfl)
      (fun t => ?_) (.inl ⟨by rw [e₀]; norm_num, by rw [e₁]; norm_num, rfl⟩)
      (.inr (.inr ⟨by rw [e₀, e₁]; norm_num, rfl⟩))
    have hne : (1 / 2 + 3 / 2 * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) : ℂ) ≠ 0 := fun h => by
      have := he t
      rw [h, inv_zero] at this
      exact (mem_twicePuncturedPlane.1 (innerMap (circleCurve t)).2).1 this
    refine ⟨3 / 2 / Complex.normSq (1 / 2 + 3 / 2 * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)),
      div_pos (by norm_num) (Complex.normSq_pos.2 hne), ?_⟩
    rw [he, Complex.inv_im]
    simp [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, -Complex.ofReal_neg]
    ring
  · have him : ∀ t, (innerArg (tunnelCurve t : S3)).im = side * Real.sin t ∧
        (innerArg (tunnelCurve t : S3)).re = side * max 0 (Real.cos t) := fun t => by
      simp [innerArg, tunnelCurve, innerLoopVec, -Complex.ofReal_sin]
    have hval : ∀ t, (innerMap (tunnelCurve t) : ℂ) =
        (innerPoint (innerArg (tunnelCurve t : S3)))⁻¹ := fun t => rfl
    have e₀ : (innerMap (tunnelCurve 0) : ℂ).re = 1 / 2 := by
      have h : innerArg (tunnelCurve 0 : S3) = (side : ℂ) :=
        Complex.ext (by simp [(him 0).2]) (by simp [(him 0).1])
      rw [hval, innerPoint, h, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        ← Complex.ofReal_mul, hst]
      norm_num
    have e₁ : (innerMap (tunnelCurve π) : ℂ).re = 2 := by
      have h : innerArg (tunnelCurve π : S3) = 0 :=
        Complex.ext (by simp [(him π).2]) (by simp [(him π).1])
      rw [hval, innerPoint, h]
      norm_num
    refine hasWinding_phases innerMap tunnelCurve periodic_tunnelCurve (s := -1) (.inr rfl)
      (fun t => ?_) (.inr (.inr ⟨by rw [e₀, e₁]; norm_num, rfl⟩))
      (.inr (.inl ⟨by rw [e₀]; norm_num, by rw [e₁]; norm_num, rfl⟩))
    have hne : innerPoint (innerArg (tunnelCurve t : S3)) ≠ 0 := fun e =>
      (mem_twicePuncturedPlane.1 (innerMap (tunnelCurve t)).2).1 (by rw [hval, e, inv_zero])
    refine ⟨stretch ‖innerArg (tunnelCurve t : S3)‖ * side /
      Complex.normSq (innerPoint (innerArg (tunnelCurve t : S3))),
      div_pos (mul_pos (lt_of_lt_of_le one_pos (stretch_spec _).1) (by linarith))
        (Complex.normSq_pos.2 hne), ?_⟩
    rw [hval, Complex.inv_im, div_mul_eq_mul_div]
    congr 1
    rw [innerPoint]
    simp [(him t).1]
    ring

/-- The two directions on the two loops of the first side. -/
theorem hasWinding_lineReading_loops (i : Fin 2) :
    HasWinding (fun t => lineReading i (circleCurve t)) 1 ∧
      HasWinding (fun t => lineReading i (tunnelCurve t)) (![-1, 0] i) := by
  obtain ⟨hs, hlo, hhi⟩ := side_spec
  have hc : ∀ t, (lineCoord (lineSlope i) (circleCurve t).1.1).re =
      side * (1 + lineSign i * (3 / 4)) * Real.sin t ∧
      (lineCoord (lineSlope i) (circleCurve t).1.1).im =
        -(side * (1 + lineSign i * (3 / 4)) * Real.cos t) := fun t => by
    constructor <;>
      simp [lineCoord, lineSlope, circleCurve, circleKnot_apply, circleFnVec,
        Knot.SphereTube.zCoord, Knot.SphereTube.wCoord] <;> ring
  have ht : ∀ t, (lineCoord (lineSlope i) (tunnelCurve t).1.1).re = -(side * Real.sin t) ∧
      (lineCoord (lineSlope i) (tunnelCurve t).1.1).im = -(side * max 0 (Real.cos t)) -
        lineSign i * (3 / 4) *
          √(1 - side ^ 2 * (Real.sin t ^ 2 + max 0 (Real.cos t) ^ 2)) := fun t => by
    constructor <;>
      simp [lineCoord, lineSlope, tunnelCurve, innerLoopVec,
        Knot.SphereTube.zCoord, Knot.SphereTube.wCoord]
  have hk : 0 < 1 + lineSign i * (3 / 4) := by fin_cases i <;> norm_num [lineSign]
  have hside : (0 : ℝ) < side := by linarith
  constructor
  · refine hasWinding_lineReading i circleCurve periodic_circleCurve (s := 1) (.inl rfl)
      (fun t => ⟨_, mul_pos hside hk, by rw [(hc t).1]; push_cast; ring⟩)
      (.inl ⟨?_, ?_, rfl⟩) <;>
      simp [(hc _).2, mul_pos hside hk]
  · have q : √(1 - side ^ 2) = side := by
      rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) hside.le]
      linarith
    have e₀ : (lineCoord (lineSlope i) (tunnelCurve 0).1.1).im =
        -(side * (1 + lineSign i * (3 / 4))) := by
      rw [(ht 0).2]
      simp [q]
      ring
    have e₁ : (lineCoord (lineSlope i) (tunnelCurve π).1.1).im = -(lineSign i * (3 / 4)) := by
      rw [(ht π).2]
      simp
    refine hasWinding_lineReading i tunnelCurve periodic_tunnelCurve (s := -1) (.inr rfl)
      (fun t => ⟨side, hside, by rw [(ht t).1]; push_cast; ring⟩) ?_
    rw [e₀, e₁]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · refine .inl ⟨?_, ?_, by simp⟩ <;> norm_num [lineSign]
      linarith
    · refine .inr (.inr ⟨mul_pos_of_neg_of_neg ?_ ?_, by simp⟩) <;> norm_num [lineSign]
      linarith

/-- **The linking table**: the directions of `z ± (3/4) i w` on the arms. -/
theorem hasWinding_lineReading_arms (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1)
    (A B : C(ℝ, sideOne)) (hA : ∀ t, (A t : S3) = exteriorMap (armA sa t))
    (hB : ∀ t, (B t : S3) = exteriorMap (armB sb t)) (i : Fin 2) :
    HasWinding (fun t => lineReading i (A t)) (-sa) ∧
      HasWinding (fun t => lineReading i (B t)) (![0, -sb] i) := by
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := hasWinding_arms_one ha hb A B hA hB
  obtain ⟨⟨c₀, c₁⟩, u₀, u₁⟩ := hasWinding_loops_one
  obtain ⟨lc, lu⟩ := hasWinding_lineReading_loops i
  have hdual : ∀ j l, HasWinding (fun t => (![phaseZero, phaseOne] j).comp innerMap
      (![circleCurve, tunnelCurve] l t)) (if j = l then 1 else 0) := fun j l => by
    fin_cases j <;> fin_cases l
    exacts [c₀, u₀, c₁, u₁]
  have key : ∀ (γ : C(ℝ, sideOne)), γ (2 * π) = γ 0 → ∀ {n₀ n₁ : ℤ},
      HasWinding (fun t => phaseZero (innerMap (γ t))) n₀ →
      HasWinding (fun t => phaseOne (innerMap (γ t))) n₁ →
        HasWinding (fun t => lineReading i (γ t)) (n₀ * 1 + n₁ * ![-1, 0] i) :=
      fun γ hγ n₀ n₁ h₀ h₁ =>
    hasWinding_of_dual isSmoothHandlebody_sideOne
      (fun j => (![phaseZero, phaseOne] j).comp innerMap)
      ![circleCurve, tunnelCurve]
      (fun l => by
        fin_cases l
        exacts [periodic_circleCurve.eq, periodic_tunnelCurve.eq])
      hdual γ hγ (n := ![n₀, n₁]) (fun j => by fin_cases j; exacts [h₀, h₁]) (lineReading i)
      (a := ![1, ![-1, 0] i]) (fun j => by fin_cases j; exacts [lc, lu])
  have pA : A (2 * π) = A 0 := Subtype.ext <| by
    rw [hA, hA, armA, (periodic_liftedCircle _ _ _ _ _ _).eq]
  have pB : B (2 * π) = B 0 := Subtype.ext <| by
    rw [hB, hB, armB, (periodic_liftedCircle _ _ _ _ _ _).eq]
  have kA := key A pA a₀ a₁
  have kB := key B pB b₀ b₁
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp at kA kB ⊢; exact ⟨kA, kB⟩

end FloerLinks.Greene.Fibre

end
