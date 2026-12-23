/-
The shear of a solid torus that carries meridian discs onto discs bounded by the staircases.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.StairCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The shear of the solid torus

In the coordinates `(t, w)` of the solid torus the lattice point `x` of the boundary is at
`t = π ℓ x / h` and the angle `π (b x₂ - a x₁) / h` (`Gauge.SeifertTorsion.Slope.latticeCoord`).
The shear moves `(t, w)` by `‖w‖` times a delay along the lines of constant `δ`, so that the
boundary of the disc `t = k π` goes onto the staircase `k`.

* `Gauge.SeifertTorsion.Slope.shear`: the shear.
* `Gauge.SeifertTorsion.Slope.injOn_shear`, `Gauge.SeifertTorsion.Slope.surjOn_shear`: it is a
  bijection of the solid torus.
* `Gauge.SeifertTorsion.Slope.exists_shear_eq_latticeCoord`: where the lattice points come from.
-/

open Filter Metric Set Topology
open Real (pi_pos)

noncomputable section

namespace Gauge.SeifertTorsion.Slope

variable (s : Slope) (h : ℤ)

/-- The change of `δ` along the dual slope. -/
def drift : ℝ := s.b + s.sgn * s.a

/-- The delay of the shear, in the coordinate `t`. -/
def delay (t θ : ℝ) : ℝ :=
  Real.pi / h * s.shearHeight h (t / Real.pi, h / Real.pi * (s.width * θ + s.drift * t)) - t

/-- The delay is continuous. -/
theorem continuous_delay : Continuous fun p : ℝ × ℝ => s.delay h p.1 p.2 :=
  ((s.continuous_shearHeight h).comp
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (p.1 / Real.pi, (h : ℝ) / Real.pi * (s.width * p.2 + s.drift * p.1)))).const_mul _
          |>.sub continuous_fst

/-- The delay is periodic in the angle. -/
theorem periodic_delay (t : ℝ) : Function.Periodic (s.delay h t) (2 * Real.pi) := by
  intro θ
  have e : (h : ℝ) / Real.pi * (s.width * (θ + 2 * Real.pi) + s.drift * t) =
      h / Real.pi * (s.width * θ + s.drift * t) + ((2 * h * s.width : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [delay, delay, e, (s.shearHeight_translate h _ _).2]

/-- The delay on an angle. -/
def delayAngle (p : ℝ × Real.Angle) : ℝ := (s.periodic_delay h p.1).lift p.2

/-- The delay is continuous on the angles. -/
theorem continuous_delayAngle : Continuous (s.delayAngle h) := by
  have hq : IsOpenQuotientMap (fun θ : ℝ => (θ : Real.Angle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  refine (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.1 ?_
  exact s.continuous_delay h

/-- The shear of the solid torus. -/
def shear (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + ‖p.2‖ * s.delayAngle h (p.1, (Complex.arg p.2 : Real.Angle)),
    p.2 * Complex.exp ((-(s.drift / s.width *
      (‖p.2‖ * s.delayAngle h (p.1, (Complex.arg p.2 : Real.Angle)))) : ℝ) * Complex.I))

/-- The shear in polar coordinates. -/
theorem shear_exp (t θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    s.shear h (t, r * Complex.exp (θ * Complex.I)) = (t + r * s.delay h t θ,
      r * Complex.exp (((θ - s.drift / s.width * (r * s.delay h t θ) : ℝ) : ℂ) * Complex.I)) := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [shear]
  have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr, mul_one]
  have ha : ((Complex.arg ((r : ℂ) * Complex.exp (θ * Complex.I)) : ℝ) : Real.Angle) = θ := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr' (θ : Real.Angle)
  rw [shear, hn, ha, mul_assoc, ← Complex.exp_add]
  refine Prod.ext rfl ?_
  show (r : ℂ) * Complex.exp _ = _
  congr 2
  show (θ : ℂ) * Complex.I + ((-(s.drift / s.width * (r * s.delay h t θ)) : ℝ) : ℂ) * Complex.I = _
  push_cast
  ring

/-- The shear keeps the distance from the core. -/
theorem norm_shear (p : ℝ × ℂ) : ‖(s.shear h p).2‖ = ‖p.2‖ := by
  rw [shear, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

variable {s h}

/-- The delay is bounded. -/
theorem abs_delay_le (hh : s.width ≤ h) (t θ : ℝ) : |s.delay h t θ| ≤ 3 * Real.pi := by
  have hpos : (0 : ℝ) < h := Int.cast_pos.2 (s.width_pos.trans_le hh)
  have h1 := s.abs_shearHeight_sub_le h hh (t / Real.pi) (h / Real.pi * (s.width * θ + s.drift * t))
  rw [delay, show Real.pi / h * s.shearHeight h (t / Real.pi,
      h / Real.pi * (s.width * θ + s.drift * t)) - t =
    Real.pi / h * (s.shearHeight h (t / Real.pi,
        h / Real.pi * (s.width * θ + s.drift * t)) - t / Real.pi * h) by
      field_simp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / h)]
  calc _ ≤ Real.pi / h * (3 * h) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 3 * Real.pi := by field_simp

/-- The shear is continuous. -/
theorem continuous_shear (hh : s.width ≤ h) : Continuous (s.shear h) := by
  have key : Continuous fun p : ℝ × ℂ =>
      ‖p.2‖ * s.delayAngle h (p.1, (Complex.arg p.2 : Real.Angle)) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    rcases eq_or_ne p.2 0 with hp | hp
    · rw [ContinuousAt, hp, norm_zero, zero_mul]
      refine squeeze_zero_norm (a := fun q : ℝ × ℂ => 3 * Real.pi * ‖q.2‖) (fun q => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_delay_le hh _ _) (norm_nonneg _)
      · simpa [hp] using ((continuous_snd.norm.const_mul (3 * Real.pi)).tendsto p)
    · exact continuous_snd.norm.continuousAt.mul ((s.continuous_delayAngle h).continuousAt.comp
        (continuous_fst.continuousAt.prodMk
          ((Complex.continuousAt_arg_coe_angle hp).comp continuous_snd.continuousAt)))
  exact (continuous_fst.add key).prodMk (continuous_snd.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (key.const_mul _).neg).mul continuous_const)))

/-- The shear commutes with a turn of `t`. -/
theorem shear_add_two_pi (p : ℝ × ℂ) (hh : h ≠ 0) (k : ℤ) :
    s.shear h (p.1 + k * (2 * Real.pi), p.2) =
      ((s.shear h p).1 + k * (2 * Real.pi), (s.shear h p).2) := by
  have hd : ∀ t θ, s.delay h (t + 2 * Real.pi) θ = s.delay h t θ := by
    intro t θ
    have e : (h : ℝ) / Real.pi * (s.width * θ + s.drift * (t + 2 * Real.pi)) =
        h / Real.pi * (s.width * θ + s.drift * t) + ((2 * h * (s.b + s.sgn * s.a) : ℤ) : ℝ) := by
      rw [drift]
      push_cast
      field_simp
      ring
    have h0 : (h : ℝ) ≠ 0 := Int.cast_ne_zero.2 hh
    rw [delay, delay, e, show (t + 2 * Real.pi) / Real.pi = t / Real.pi + 2 by field_simp,
      (s.shearHeight_translate h _ _).1]
    push_cast
    field_simp
    ring
  have hper : ∀ θ : Real.Angle, s.delayAngle h (p.1 + k * (2 * Real.pi), θ) =
      s.delayAngle h (p.1, θ) := by
    intro θ
    induction θ using Real.Angle.induction_on with
    | _ θ => exact (show Function.Periodic (fun t => s.delay h t θ) (2 * Real.pi) from
        fun t => hd t θ).int_mul k p.1
  simp only [shear, hper]
  exact Prod.ext (by ring) rfl

/-- Along a line of the shear the new `t` is strictly increasing. -/
theorem strictMono_shearTime (hh : s.width ≤ h) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (S : ℝ) :
    StrictMono fun t => t + r * (Real.pi / h * s.shearHeight h (t / Real.pi, S) - t) := by
  intro t t' htt
  have hpos : (0 : ℝ) < h := Int.cast_pos.2 (s.width_pos.trans_le hh)
  have h1 := s.strictMono_shearHeight h hh S (div_lt_div_of_pos_right htt pi_pos)
  have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < Real.pi / h)
  simp only at h2 ⊢
  rcases hr.1.eq_or_lt with rfl | h0
  · simpa using htt
  nlinarith [hr.2]

/-- The shear is injective on the solid torus. -/
theorem injOn_shear (hh : s.width ≤ h) : InjOn (s.shear h) {p | ‖p.2‖ ≤ 1} := by
  rintro ⟨t, w⟩ hw ⟨t', w'⟩ - he
  have hn : ‖w‖ = ‖w'‖ := by rw [← s.norm_shear h (t, w), he, s.norm_shear]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, w = ‖w‖ * Complex.exp (θ * Complex.I) :=
    ⟨_, (Complex.norm_mul_exp_arg_mul_I w).symm⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, w' = ‖w‖ * Complex.exp (φ * Complex.I) :=
    ⟨_, by rw [hn]; exact (Complex.norm_mul_exp_arg_mul_I w').symm⟩
  rw [hθ, hφ, s.shear_exp h t θ (norm_nonneg _), s.shear_exp h t' φ (norm_nonneg _),
    Prod.mk.injEq] at he
  rcases eq_or_ne ‖w‖ 0 with h0 | h0
  · obtain rfl : w = 0 := norm_eq_zero.1 h0
    obtain rfl : w' = 0 := norm_eq_zero.1 (hn ▸ norm_zero)
    simpa using he.1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, θ - s.drift / s.width * (‖w‖ * s.delay h t θ) =
      φ + m * (2 * Real.pi) - s.drift / s.width * (‖w‖ * s.delay h t' (φ + m * (2 * Real.pi))) := by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) he.2)
    refine ⟨m, ?_⟩
    rw [(s.periodic_delay h t').int_mul m φ]
    have := congrArg Complex.im hm
    simp at this
    linarith
  have he1 : t + ‖w‖ * s.delay h t θ = t' + ‖w‖ * s.delay h t' (φ + m * (2 * Real.pi)) := by
    rw [(s.periodic_delay h t').int_mul m φ]
    exact he.1
  have hwp : (0 : ℝ) < s.width := Int.cast_pos.2 s.width_pos
  have hS : s.width * θ + s.drift * t = s.width * (φ + m * (2 * Real.pi)) + s.drift * t' := by
    linear_combination (s.width : ℝ) * hm + s.drift * he1 +
      (‖w‖ * s.delay h t θ - ‖w‖ * s.delay h t' (φ + m * (2 * Real.pi))) *
        mul_div_cancel₀ s.drift hwp.ne'
  have ht : t = t' := by
    refine (strictMono_shearTime hh ⟨norm_nonneg w, hw⟩
      (h / Real.pi * (s.width * θ + s.drift * t))).injective ?_
    simp only [delay, ← hS] at he1
    exact he1
  refine Prod.ext ht ?_
  subst ht
  have e : θ = φ + m * (2 * Real.pi) := by
    have := congrArg (· / (s.width : ℝ)) (show (s.width : ℝ) * θ =
      s.width * (φ + m * (2 * Real.pi)) by linarith)
    simpa [mul_div_cancel_left₀ _ hwp.ne'] using this
  show w = w'
  rw [hθ, hφ, e]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  push_cast
  ring

/-- For every target there is a source on the line of the shear. -/
theorem exists_shearTime_eq (hh : s.width ≤ h) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (S T : ℝ) :
    ∃ t, t + r * (Real.pi / h * s.shearHeight h (t / Real.pi, S) - t) = T := by
  have hpos : (0 : ℝ) < h := Int.cast_pos.2 (s.width_pos.trans_le hh)
  have hc : Continuous fun t => t + r * (Real.pi / h * s.shearHeight h (t / Real.pi, S) - t) := by
    have h1 : Continuous fun t : ℝ => s.shearHeight h (t / Real.pi, S) :=
      (s.continuous_shearHeight h).comp (by fun_prop)
    fun_prop
  have hb : ∀ t, |r * (Real.pi / h * s.shearHeight h (t / Real.pi, S) - t)| ≤ 3 * Real.pi := by
    intro t
    rw [abs_mul, abs_of_nonneg hr.1, show Real.pi / h * s.shearHeight h (t / Real.pi, S) - t =
      Real.pi / h * (s.shearHeight h (t / Real.pi, S) - t / Real.pi * h) by field_simp, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / h)]
    calc _ ≤ 1 * (Real.pi / h * (3 * h)) := mul_le_mul hr.2 (mul_le_mul_of_nonneg_left
          (s.abs_shearHeight_sub_le h hh _ _) (by positivity)) (by positivity) zero_le_one
      _ = 3 * Real.pi := by field_simp
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (show T - 4 * Real.pi ≤ T + 4 * Real.pi by linarith [pi_pos])
    hc.continuousOn (show T ∈ Icc _ _ from
      ⟨by linarith [(abs_le.1 (hb (T - 4 * Real.pi))).2, pi_pos],
        by linarith [(abs_le.1 (hb (T + 4 * Real.pi))).1, pi_pos]⟩)
  exact ⟨t, ht⟩

/-- The shear is onto the solid torus. -/
theorem surjOn_shear (hh : s.width ≤ h) :
    SurjOn (s.shear h) {p | ‖p.2‖ ≤ 1} {p | ‖p.2‖ ≤ 1} := by
  rintro ⟨T, w⟩ hw
  have hwp : (s.width : ℝ) ≠ 0 := Int.cast_ne_zero.2 s.width_pos.ne'
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, w = ‖w‖ * Complex.exp (φ * Complex.I) :=
    ⟨_, (Complex.norm_mul_exp_arg_mul_I w).symm⟩
  obtain ⟨t, ht⟩ := exists_shearTime_eq hh ⟨norm_nonneg w, hw⟩
    (h / Real.pi * (s.width * φ + s.drift * T)) T
  have hθ : s.width * (φ + s.drift / s.width * (T - t)) + s.drift * t =
      s.width * φ + s.drift * T := by field_simp; ring
  have hd : ‖w‖ * s.delay h t (φ + s.drift / s.width * (T - t)) = T - t := by
    rw [delay, hθ]
    linarith
  refine ⟨(t, ‖w‖ * Complex.exp ((φ + s.drift / s.width * (T - t) : ℝ) * Complex.I)), ?_, ?_⟩
  · show ‖_‖ ≤ 1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, norm_norm, mul_one]
    exact hw
  · rw [s.shear_exp h _ _ (norm_nonneg w), hd]
    refine Prod.ext (by ring) ?_
    show _ = w
    rw [add_sub_cancel_right, ← hφ]

variable (s h)

/-- The lattice point `x` on the boundary of the solid torus. -/
def latticeCoord (x : ℝ × ℝ) : ℝ × ℂ :=
  (Real.pi * ((s.α : ℝ) * x.1 - s.β * x.2) / h,
    Complex.exp (((Real.pi * ((s.b : ℝ) * x.2 - s.a * x.1) / h : ℝ) : ℂ) * Complex.I))

variable {s h}

/-- A lattice point comes from a point of the boundary whose `t` compares with `k π` as the
height over the staircase `k` does with `0`. -/
theorem exists_shear_eq_latticeCoord (hh : s.width ≤ h) (x : ℝ × ℝ) :
    ∃ t θ : ℝ, s.shear h (t, Complex.exp (θ * Complex.I)) = s.latticeCoord h x ∧
      ∀ k : ℤ, (0 < s.height h k x ↔ k * Real.pi < t) ∧ (s.height h k x < 0 ↔ t < k * Real.pi) := by
  have hpos : (0 : ℝ) < h := Int.cast_pos.2 (s.width_pos.trans_le hh)
  have hwp : (s.width : ℝ) ≠ 0 := Int.cast_ne_zero.2 s.width_pos.ne'
  set S := x.1 + s.sgn * x.2 with hS
  set L := (s.α : ℝ) * x.1 - s.β * x.2 with hL
  obtain ⟨t, ht⟩ := exists_shearTime_eq hh
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) S (Real.pi * L / h)
  have hG : s.shearHeight h (t / Real.pi, S) = L := by
    field_simp at ht
    nlinarith [ht, pi_pos]
  set φ := Real.pi * ((s.b : ℝ) * x.2 - s.a * x.1) / h with hφ
  have hline : (h : ℝ) / Real.pi * (s.width * (φ + s.drift / s.width * (Real.pi * L / h - t)) +
      s.drift * t) = S := by
    have hdet : (s.α : ℝ) * s.b - s.β * s.a = 1 := by exact_mod_cast s.det
    have hw : (s.width : ℝ) = s.β + s.sgn * s.α := by exact_mod_cast s.width_eq
    rw [hφ, hL, hS, drift]
    field_simp
    rw [hw]
    linear_combination Real.pi * (x.1 + s.sgn * x.2) * hdet
  refine ⟨t, φ + s.drift / s.width * (Real.pi * L / h - t), ?_, fun k => ?_⟩
  · have h1 := s.shear_exp h t (φ + s.drift / s.width * (Real.pi * L / h - t)) zero_le_one
    simp only [Complex.ofReal_one, one_mul] at h1
    rw [h1, delay, hline, hG, latticeCoord]
    refine Prod.ext (by ring) ?_
    show Complex.exp _ = Complex.exp _
    congr 3
    rw [hφ]
    ring
  · have e : s.height h k x = s.shearHeight h (t / Real.pi, S) - s.shearHeight h ((k : ℝ), S) := by
      rw [hG, s.shearHeight_intCast, height]
    have hm := s.strictMono_shearHeight h hh S
    rw [e, sub_pos, sub_neg, hm.lt_iff_lt, hm.lt_iff_lt, lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
    exact ⟨Iff.rfl, Iff.rfl⟩

end Gauge.SeifertTorsion.Slope
