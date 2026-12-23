/-
Coordinates on the solid torus `D² × S¹`: polar and cylindrical coordinates of a tube.
-/
import Canon.Lemmas.Riemannian.Warped
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Coordinates on a solid torus

The solid torus `D² × S¹` is the quotient of a tube of radius `R` about a line by a screw motion.
With the lattice of the boundary torus spanned by `(2π / c, 0)` and `(τ, h)`:

* `Hyperbolic.Tube.discPoint s u`: the point `s u` of the closed unit disc.
* `Hyperbolic.Tube.polar R c τ h`: polar coordinates `(r, x, y)`, sent to the disc point of radius
  `r / R` and angle `c (x - τ y / h)` and to the angle `2π y / h` along the core.
* `Hyperbolic.Tube.core R c τ h`: cylindrical coordinates `(ζ, η)`, sent to the disc point
  `(ζ / R) e^{-iτη/h}` and to the angle `2π η / (c h)` along the core.
* `Hyperbolic.Tube.isLocalHomeomorphOn_core`, `Hyperbolic.Tube.core_eq_core_iff`,
  `Hyperbolic.Tube.exists_core_eq`: on the open tube the cylindrical coordinates are a local
  homeomorphism onto the solid torus, whose fibres are the orbits of the screw motion
  `(ζ, η) ↦ (ζ e^{icτ}, η + c h)`.
* `Hyperbolic.Tube.polar_eq_core`: `polar (r, x, y) = core (r e^{icx}, c y)`.

The local homeomorphism is the composite of the twist `Hyperbolic.Tube.coreTwist`, a
homeomorphism of `ℂ × ℝ`, with the chart `Hyperbolic.Tube.discChart` of the open disc and the
exponential map of the circle.
-/

open Metric Riemannian Set Topology

noncomputable section

namespace Hyperbolic.Tube

/-- The point `s u` of the closed unit disc, for `s ∈ [0, 1]` and `u` on the unit circle. -/
def discPoint (s : Set.Icc (0 : ℝ) 1) (u : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(s : ℝ) * (u : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg s.2.1]
    exact s.2.2⟩

/-- Polar coordinates `(r, x, y)` on the solid torus `D² × S¹`: radius `r / R`, angle
`c (x - τ y / h)` in the disc, angle `2π y / h` along the core. -/
def polar (R c τ h : ℝ) (y : E3) : closedBall (0 : ℂ) 1 × Circle :=
  (discPoint (Set.projIcc 0 1 zero_le_one (y 0 / R)) (Circle.exp (c * (y 1 - τ * y 2 / h))),
    Circle.exp (2 * Real.pi * y 2 / h))

/-- Cylindrical coordinates `(ζ, η)` on the solid torus: the disc point `(ζ / R) e^{-iτη/h}`
(clamped to the disc) and the angle `2π η / (c h)` along the core. -/
def core (R c τ h : ℝ) (p : ℂ × ℝ) : closedBall (0 : ℂ) 1 × Circle :=
  (discPoint (Set.projIcc 0 1 zero_le_one (‖p.1‖ / R))
      (Circle.exp (Complex.arg p.1 - τ * p.2 / h)),
    Circle.exp (2 * Real.pi * p.2 / (c * h)))

variable {R c τ h : ℝ}

/-- The complex number of a point `s u` of the disc. -/
theorem coe_discPoint (s : Set.Icc (0 : ℝ) 1) (u : Circle) :
    ((discPoint s u : closedBall (0 : ℂ) 1) : ℂ) = (s : ℝ) * (u : ℂ) :=
  rfl

/-- The point `s u` of the disc has modulus `s`. -/
theorem norm_discPoint (s : Set.Icc (0 : ℝ) 1) (u : Circle) :
    ‖((discPoint s u : closedBall (0 : ℂ) 1) : ℂ)‖ = s := by
  rw [coe_discPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg s.2.1]

/-- A number of `[0, 1]` is not moved by the projection onto `[0, 1]`. -/
theorem coe_projIcc_div {r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ R) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one (r / R) : Set.Icc (0 : ℝ) 1) : ℝ) = r / R := by
  rw [Set.projIcc_of_mem zero_le_one ⟨div_nonneg hr hR.le, (div_le_one hR).2 hrR⟩]

/-- The disc component of the cylindrical coordinates is `(ζ / R) e^{-iτη/h}`. -/
theorem coe_core_fst (hR : 0 < R) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ R) :
    ((core R c τ h p).1 : ℂ) = p.1 / R * (Circle.exp (-(τ * p.2 / h)) : ℂ) := by
  change ((discPoint _ _ : closedBall (0 : ℂ) 1) : ℂ) = _
  rw [coe_discPoint, coe_projIcc_div hR (norm_nonneg _) hp, sub_eq_add_neg, Circle.exp_add,
    Circle.coe_mul, Circle.coe_exp]
  have h1 := Complex.norm_mul_exp_arg_mul_I p.1
  push_cast
  rw [← mul_assoc, div_mul_eq_mul_div, h1]

/-- The disc component of the cylindrical coordinates of a point of the closed tube has modulus
`|ζ| / R`. -/
theorem norm_core_fst (hR : 0 < R) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ R) :
    ‖((core R c τ h p).1 : ℂ)‖ = ‖p.1‖ / R := by
  change ‖((discPoint _ _ : closedBall (0 : ℂ) 1) : ℂ)‖ = _
  rw [norm_discPoint, coe_projIcc_div hR (norm_nonneg _) hp]

/-- The point with polar coordinates `(r, x, y)` lies at radius `r / R` in the disc. -/
theorem norm_polar_fst (hR : 0 < R) {y : E3} (hy : 0 ≤ y 0 ∧ y 0 ≤ R) :
    ‖((polar R c τ h y).1 : ℂ)‖ = y 0 / R := by
  change ‖((discPoint _ _ : closedBall (0 : ℂ) 1) : ℂ)‖ = _
  rw [norm_discPoint, coe_projIcc_div hR hy.1 hy.2]

/-- Every point of the solid torus has cylindrical coordinates `(ζ, η)`, with `|ζ|` equal to `R`
times its distance from the core circle. -/
theorem exists_core_eq (hR : 0 < R) (hc : 0 < c) (hh : h ≠ 0)
    (q : closedBall (0 : ℂ) 1 × Circle) :
    ∃ p : ℂ × ℝ, ‖p.1‖ = R * ‖(q.1 : ℂ)‖ ∧ core R c τ h p = q := by
  set η : ℝ := Complex.arg (q.2 : ℂ) * (c * h) / (2 * Real.pi) with hη
  set ζ : ℂ := R * (q.1 : ℂ) * (Circle.exp (τ * η / h) : ℂ) with hζ
  have hnorm : ‖ζ‖ = R * ‖(q.1 : ℂ)‖ := by
    rw [hζ, norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  have hq1 : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
  have hle : ‖ζ‖ ≤ R := by
    rw [hnorm]
    exact mul_le_of_le_one_right hR.le hq1
  refine ⟨(ζ, η), hnorm, Prod.ext (Subtype.ext ?_) ?_⟩
  · rw [coe_core_fst hR hle]
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have h1 : (Circle.exp (τ * η / h) : ℂ) * (Circle.exp (-(τ * η / h)) : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
    change ζ / R * (Circle.exp (-(τ * η / h)) : ℂ) = (q.1 : ℂ)
    rw [hζ, mul_assoc, mul_div_cancel_left₀ _ hR', mul_assoc, h1, mul_one]
  · change Circle.exp (2 * Real.pi * η / (c * h)) = q.2
    have h2 : 2 * Real.pi * η / (c * h) = Complex.arg (q.2 : ℂ) := by
      rw [hη]
      have := Real.pi_pos
      field_simp
    rw [h2, Circle.exp_arg]

/-- Two points of the open tube have the same image in the solid torus exactly when they differ
by a power of the screw motion `(ζ, η) ↦ (ζ e^{icτ}, η + c h)`. -/
theorem core_eq_core_iff (hR : 0 < R) (hc : 0 < c) (hh : h ≠ 0) {p p' : ℂ × ℝ}
    (hp : ‖p.1‖ < R) (hp' : ‖p'.1‖ < R) :
    core R c τ h p = core R c τ h p' ↔
      ∃ n : ℤ, p'.2 = p.2 + n * (c * h) ∧ p'.1 = p.1 * (Circle.exp (n * (c * τ)) : ℂ) := by
  have hch : c * h ≠ 0 := mul_ne_zero hc.ne' hh
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro heq
    have h2 : Circle.exp (2 * Real.pi * p.2 / (c * h)) =
        Circle.exp (2 * Real.pi * p'.2 / (c * h)) := congrArg Prod.snd heq
    have h1 : ((core R c τ h p).1 : ℂ) = ((core R c τ h p').1 : ℂ) := by rw [heq]
    rw [coe_core_fst hR hp.le, coe_core_fst hR hp'.le] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have e1 : 2 * Real.pi * p.2 / (c * h) * (c * h) = 2 * Real.pi * p.2 := div_mul_cancel₀ _ hch
    have e2 : 2 * Real.pi * p'.2 / (c * h) * (c * h) = 2 * Real.pi * p'.2 :=
      div_mul_cancel₀ _ hch
    have key : 2 * Real.pi * p.2 = 2 * Real.pi * (p'.2 + m * (c * h)) := by
      rw [← e1, hm, add_mul, e2]
      ring
    have hp2 : p.2 = p'.2 + m * (c * h) := mul_left_cancel₀ hpi key
    refine ⟨-m, ?_, ?_⟩
    · rw [hp2]
      push_cast
      ring
    · have hsplit : -(τ * p.2 / h) = -(τ * p'.2 / h) + ((-m : ℤ) : ℝ) * (c * τ) := by
        rw [hp2]
        push_cast
        field_simp
        ring
      rw [hsplit, Circle.exp_add, Circle.coe_mul] at h1
      have hne : (Circle.exp (-(τ * p'.2 / h)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
      have h3 : p.1 * (Circle.exp (((-m : ℤ) : ℝ) * (c * τ)) : ℂ) = p'.1 := by
        have h4 : (p.1 * (Circle.exp (((-m : ℤ) : ℝ) * (c * τ)) : ℂ)) *
            ((Circle.exp (-(τ * p'.2 / h)) : ℂ) / R) =
            p'.1 * ((Circle.exp (-(τ * p'.2 / h)) : ℂ) / R) := by
          linear_combination h1
        exact mul_right_cancel₀ (div_ne_zero hne hR') h4
      exact h3.symm
  · rintro ⟨n, h2, h1⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [coe_core_fst hR hp.le, coe_core_fst hR hp'.le, h1, h2]
      have hsplit : -(τ * (p.2 + n * (c * h)) / h) = -(τ * p.2 / h) + -((n : ℝ) * (c * τ)) := by
        field_simp
        ring
      rw [hsplit, Circle.exp_add, Circle.coe_mul]
      have h5 : (Circle.exp ((n : ℝ) * (c * τ)) : ℂ) * (Circle.exp (-((n : ℝ) * (c * τ))) : ℂ)
          = 1 := by
        rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
      linear_combination (-(p.1 / R * (Circle.exp (-(τ * p.2 / h)) : ℂ))) * h5
    · change Circle.exp (2 * Real.pi * p.2 / (c * h)) = Circle.exp (2 * Real.pi * p'.2 / (c * h))
      rw [Circle.exp_eq_exp]
      refine ⟨-n, ?_⟩
      rw [h2]
      push_cast
      field_simp
      ring

/-- The interior of the closed unit disc as an open subset of the plane: the inclusion of the
disc into the plane on the open disc, with its inverse. -/
def discChart : OpenPartialHomeomorph (closedBall (0 : ℂ) 1) ℂ where
  toFun := Subtype.val
  invFun w := if hw : ‖w‖ ≤ 1 then ⟨w, mem_closedBall_zero_iff.2 hw⟩ else ⟨0, by simp⟩
  source := {x | ‖(x : ℂ)‖ < 1}
  target := ball 0 1
  map_source' x hx := mem_ball_zero_iff.2 hx
  map_target' w hw := by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    simp only [dif_pos hw'.le]
    exact hw'
  left_inv' x hx := by
    have hx' : ‖(x : ℂ)‖ ≤ 1 := le_of_lt hx
    simp only [dif_pos hx']
  right_inv' w hw := by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    simp only [dif_pos hw'.le]
  open_source := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  open_target := isOpen_ball
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (ball (0 : ℂ) 1).domRestrict (fun w : ℂ =>
        if hw : ‖w‖ ≤ 1 then (⟨w, mem_closedBall_zero_iff.2 hw⟩ : closedBall (0 : ℂ) 1)
        else ⟨0, by simp⟩) =
        fun w => ⟨w.1, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 w.2).le⟩ := by
      funext w
      have hw := (mem_ball_zero_iff.1 w.2).le
      change (if hw : ‖(w : ℂ)‖ ≤ 1 then
        (⟨(w : ℂ), mem_closedBall_zero_iff.2 hw⟩ : closedBall (0 : ℂ) 1) else ⟨0, by simp⟩) = _
      rw [dif_pos hw]
    rw [h]
    exact Continuous.subtype_mk continuous_subtype_val _

/-- On the open disc the inverse of the chart of the disc is the identity. -/
theorem coe_discChart_symm {w : ℂ} (hw : ‖w‖ < 1) :
    ((discChart.symm w : closedBall (0 : ℂ) 1) : ℂ) = w := by
  change ((if hw : ‖w‖ ≤ 1 then (⟨w, mem_closedBall_zero_iff.2 hw⟩ : closedBall (0 : ℂ) 1)
    else ⟨0, by simp⟩ : closedBall (0 : ℂ) 1) : ℂ) = w
  rw [dif_pos hw.le]

/-- The twist `(ζ, η) ↦ ((ζ / R) e^{-iτη/h}, 2πη / (c h))` of the product of the plane and the
line, a homeomorphism. -/
def coreTwist (τ : ℝ) (hR : R ≠ 0) (hch : c * h ≠ 0) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun p := (p.1 / R * (Circle.exp (-(τ * p.2 / h)) : ℂ), 2 * Real.pi * p.2 / (c * h))
  invFun q := (R * q.1 * (Circle.exp (τ * (q.2 * (c * h) / (2 * Real.pi)) / h) : ℂ),
    q.2 * (c * h) / (2 * Real.pi))
  left_inv p := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
    have hc : c ≠ 0 := left_ne_zero_of_mul hch
    have hh : h ≠ 0 := right_ne_zero_of_mul hch
    have hs : 2 * Real.pi * p.2 / (c * h) * (c * h) / (2 * Real.pi) = p.2 := by
      field_simp
    refine Prod.ext ?_ hs
    simp only [hs]
    have h1 : (Circle.exp (-(τ * p.2 / h)) : ℂ) * (Circle.exp (τ * p.2 / h) : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one]
    rw [← mul_assoc, mul_div_cancel₀ _ hR', mul_assoc, h1, mul_one]
  right_inv q := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
    have hc : c ≠ 0 := left_ne_zero_of_mul hch
    have hh : h ≠ 0 := right_ne_zero_of_mul hch
    have hs : 2 * Real.pi * (q.2 * (c * h) / (2 * Real.pi)) / (c * h) = q.2 := by
      field_simp
    refine Prod.ext ?_ hs
    have h1 : (Circle.exp (τ * (q.2 * (c * h) / (2 * Real.pi)) / h) : ℂ) *
        (Circle.exp (-(τ * (q.2 * (c * h) / (2 * Real.pi)) / h)) : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
    change R * q.1 * (Circle.exp (τ * (q.2 * (c * h) / (2 * Real.pi)) / h) : ℂ) / R *
      (Circle.exp (-(τ * (q.2 * (c * h) / (2 * Real.pi)) / h)) : ℂ) = q.1
    rw [mul_assoc, mul_div_cancel_left₀ _ hR', mul_assoc, h1, mul_one]
  continuous_toFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact (continuous_fst.div_const _).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact (continuous_const.mul continuous_fst).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))

/-- On the open tube the cylindrical coordinates are a local homeomorphism into the solid
torus. -/
theorem isLocalHomeomorphOn_core (hR : 0 < R) (hc : c ≠ 0) (hh : h ≠ 0) :
    IsLocalHomeomorphOn (core R c τ h) {p | ‖p.1‖ < R} := by
  refine IsLocalHomeomorphOn.mk _ _ fun p hp => ?_
  obtain ⟨eC, heC, hexp⟩ := isLocalHomeomorph_circleExp (2 * Real.pi * p.2 / (c * h))
  have hnorm : ∀ q : ℂ × ℝ, ‖q.1 / R * (Circle.exp (-(τ * q.2 / h)) : ℂ)‖ = ‖q.1‖ / R := by
    intro q
    rw [norm_mul, Circle.norm_coe, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  refine ⟨(coreTwist τ hR.ne' (mul_ne_zero hc hh)).toOpenPartialHomeomorph.trans
    (discChart.symm.prod eC), ?_, ?_⟩
  · refine ⟨mem_univ _, ?_, heC⟩
    change _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    change ‖p.1 / R * (Circle.exp (-(τ * p.2 / h)) : ℂ)‖ < 1
    rw [hnorm, div_lt_one hR]
    exact hp
  · rintro q ⟨-, hq1, hq2⟩
    have hq1' : ‖q.1 / R * (Circle.exp (-(τ * q.2 / h)) : ℂ)‖ < 1 := mem_ball_zero_iff.1 hq1
    have hqR : ‖q.1‖ ≤ R := by
      rw [hnorm, div_lt_one hR] at hq1'
      exact hq1'.le
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [coe_core_fst hR hqR]
      exact (coe_discChart_symm hq1').symm
    · change Circle.exp (2 * Real.pi * q.2 / (c * h)) = eC (2 * Real.pi * q.2 / (c * h))
      rw [hexp]

/-- The two coordinate systems agree: `polar (r, x, y) = core (r e^{icx}, c y)`. -/
theorem polar_eq_core (hc : c ≠ 0) {y : E3} (hy : 0 < y 0) :
    polar R c τ h y =
      core R c τ h ((y 0 : ℂ) * (Circle.exp (c * y 1) : ℂ), c * y 2) := by
  have h1 : ‖(y 0 : ℂ) * (Circle.exp (c * y 1) : ℂ)‖ = y 0 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have h2 : Circle.exp (Complex.arg ((y 0 : ℂ) * (Circle.exp (c * y 1) : ℂ)) -
      τ * (c * y 2) / h) = Circle.exp (c * (y 1 - τ * y 2 / h)) := by
    rw [Complex.arg_real_mul _ hy, sub_eq_add_neg, Circle.exp_add, Circle.exp_arg,
      ← Circle.exp_add]
    congr 1
    ring
  have h3 : 2 * Real.pi * (c * y 2) / (c * h) = 2 * Real.pi * y 2 / h := by
    by_cases hh : h = 0
    · simp [hh]
    · field_simp
  unfold polar core
  simp only [h1, h2, h3]

end Hyperbolic.Tube
