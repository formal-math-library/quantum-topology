/-
Points, arcs and model maps of the closed unit disc of the complex plane, and an obstruction to
deforming arcs of the circle with fixed ends.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Model maps of the closed unit disc

The closed unit disc of the complex plane has the two boundary points `-i` and `i`, which cut the
unit circle into the right arc, of non-negative real part, and the left arc, of non-positive real
part.  This file names the points `exp (i θ)` of the circle as points of the disc, the two arcs
as paths from `-i` to `i`, and a few maps of the disc:

* `HeegaardFloer.ModelDisk.incl`: the inclusion in the plane;
* `HeegaardFloer.ModelDisk.rightBigon`: the disc folded onto its right half, which is the bigon
  between the unit circle and the imaginary axis on the side of `1`;
* `HeegaardFloer.ModelDisk.leftBigon`: its mirror image in the imaginary axis;
* `HeegaardFloer.ModelDisk.wind`: the map to the circle that winds every path of the disc from
  `-i` to `i` once around the circle;
* `HeegaardFloer.ModelDisk.negDisk`, `HeegaardFloer.ModelDisk.conjDisk`: the half turn and the
  reflection in the real axis.

## Main statements

* `HeegaardFloer.ModelDisk.apply_one_eq_of_homotopy_exp`: two paths of the circle that are
  homotopic with fixed ends have lifts to the line with the same end, when the lifts start at the
  same point.
* `HeegaardFloer.ModelDisk.not_exists_homotopy_rightArc_leftArc`: inside the unit circle the
  right arc is not homotopic to the left arc with fixed ends.
* `HeegaardFloer.ModelDisk.not_exists_homotopy_const_wind`: the loop of the circle that is the
  image of the right arc under `wind` is not homotopic to the constant loop with fixed ends.
-/

noncomputable section

namespace HeegaardFloer

namespace ModelDisk

open Set Metric Complex

open scoped ComplexConjugate Real

/-! ### Points of the unit circle -/

/-- The point `exp (i θ)` of the unit circle, as a point of the closed unit disc. -/
def circlePt (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp (θ * I), by rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]⟩

theorem coe_circlePt (θ : ℝ) : (circlePt θ : ℂ) = Complex.exp (θ * I) := rfl

theorem norm_circlePt (θ : ℝ) : ‖(circlePt θ : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem re_circlePt (θ : ℝ) : (circlePt θ : ℂ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ

theorem im_circlePt (θ : ℝ) : (circlePt θ : ℂ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ

theorem continuous_circlePt : Continuous circlePt :=
  Continuous.subtype_mk (by fun_prop) _

/-- The point of angle `-π / 2` is `-i`. -/
theorem coe_circlePt_neg_pi_div_two : (circlePt (-(π / 2)) : ℂ) = -I := by
  apply Complex.ext
  · rw [re_circlePt]
    simp
  · rw [im_circlePt]
    simp

/-- The point of angle `π / 2` is `i`. -/
theorem coe_circlePt_pi_div_two : (circlePt (π / 2) : ℂ) = I := by
  apply Complex.ext
  · rw [re_circlePt]
    simp
  · rw [im_circlePt]
    simp

/-- A point of the unit circle of non-negative real part has an angle between `-π / 2` and
`π / 2`. -/
theorem exists_circlePt_of_re_nonneg {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (h : 0 ≤ (z : ℂ).re) :
    ∃ θ ∈ Icc (-(π / 2)) (π / 2), z = circlePt θ := by
  refine ⟨arg (z : ℂ), abs_le.1 (abs_arg_le_pi_div_two_iff.2 h), Subtype.ext ?_⟩
  rw [coe_circlePt]
  have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hz, ofReal_one, one_mul] at this
  exact this.symm

/-- A point of the unit circle of non-positive real part has an angle between `π / 2` and
`3 π / 2`. -/
theorem exists_circlePt_of_re_nonpos {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (h : (z : ℂ).re ≤ 0) :
    ∃ θ ∈ Icc (π / 2) (3 * π / 2), z = circlePt θ := by
  have h' : 0 ≤ (-(z : ℂ)).re := by
    rw [neg_re]
    linarith
  have hθ := abs_le.1 (abs_arg_le_pi_div_two_iff.2 h')
  refine ⟨arg (-(z : ℂ)) + π, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, Subtype.ext ?_⟩
  rw [coe_circlePt]
  have := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
  rw [norm_neg, hz, ofReal_one, one_mul] at this
  rw [ofReal_add, add_mul, Complex.exp_add, this, Complex.exp_pi_mul_I]
  ring

/-! ### The two arcs -/

/-- The right half of the unit circle, run from `-i` to `i`. -/
def rightArc (s : unitInterval) : closedBall (0 : ℂ) 1 :=
  circlePt (π * (s - 1 / 2))

/-- The left half of the unit circle, run from `-i` to `i`. -/
def leftArc (s : unitInterval) : closedBall (0 : ℂ) 1 :=
  circlePt (-(π / 2) - π * s)

theorem continuous_rightArc : Continuous rightArc :=
  continuous_circlePt.comp (by fun_prop)

theorem continuous_leftArc : Continuous leftArc :=
  continuous_circlePt.comp (by fun_prop)

theorem coe_rightArc_zero : (rightArc 0 : ℂ) = -I := by
  rw [rightArc, ← coe_circlePt_neg_pi_div_two]
  congr 2
  simp
  ring

theorem coe_rightArc_one : (rightArc 1 : ℂ) = I := by
  rw [rightArc, ← coe_circlePt_pi_div_two]
  congr 2
  simp
  ring

theorem norm_rightArc (s : unitInterval) : ‖(rightArc s : ℂ)‖ = 1 :=
  norm_circlePt _

theorem re_rightArc (s : unitInterval) : (rightArc s : ℂ).re = Real.sin (π * s) := by
  rw [rightArc, re_circlePt, show π * ((s : ℝ) - 1 / 2) = π * s - π / 2 by ring,
    Real.cos_sub_pi_div_two]

theorem im_rightArc (s : unitInterval) : (rightArc s : ℂ).im = -Real.cos (π * s) := by
  rw [rightArc, im_circlePt, show π * ((s : ℝ) - 1 / 2) = π * s - π / 2 by ring,
    Real.sin_sub_pi_div_two]

theorem sin_pi_mul_nonneg (s : unitInterval) : 0 ≤ Real.sin (π * s) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le s.2.2)

theorem re_rightArc_nonneg (s : unitInterval) : 0 ≤ (rightArc s : ℂ).re := by
  rw [re_rightArc]
  exact sin_pi_mul_nonneg s

theorem re_leftArc (s : unitInterval) : (leftArc s : ℂ).re = -Real.sin (π * s) := by
  rw [leftArc, re_circlePt, show -(π / 2) - π * (s : ℝ) = -(π * s + π / 2) by ring, Real.cos_neg,
    Real.cos_add_pi_div_two]

theorem im_leftArc (s : unitInterval) : (leftArc s : ℂ).im = -Real.cos (π * s) := by
  rw [leftArc, im_circlePt, show -(π / 2) - π * (s : ℝ) = -(π * s + π / 2) by ring, Real.sin_neg,
    Real.sin_add_pi_div_two]

theorem norm_leftArc (s : unitInterval) : ‖(leftArc s : ℂ)‖ = 1 :=
  norm_circlePt _

theorem re_leftArc_nonpos (s : unitInterval) : (leftArc s : ℂ).re ≤ 0 := by
  rw [re_leftArc]
  linarith [sin_pi_mul_nonneg s]

/-- The left arc is the mirror image of the right arc in the imaginary axis. -/
theorem neg_conj_rightArc (s : unitInterval) : -conj (rightArc s : ℂ) = leftArc s := by
  apply Complex.ext
  · rw [neg_re, conj_re, re_rightArc, re_leftArc]
  · rw [neg_im, conj_im, neg_neg, im_rightArc, im_leftArc]

theorem coe_leftArc_zero : (leftArc 0 : ℂ) = -I := by
  rw [← neg_conj_rightArc, coe_rightArc_zero]
  simp

theorem coe_leftArc_one : (leftArc 1 : ℂ) = I := by
  rw [← neg_conj_rightArc, coe_rightArc_one]
  simp

/-! ### Maps of the disc -/

/-- The inclusion of the closed unit disc in the complex plane. -/
def incl : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem incl_apply (z : closedBall (0 : ℂ) 1) : incl z = z := rfl

theorem neg_mem_closedBall (z : closedBall (0 : ℂ) 1) : -(z : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_neg]
  exact mem_closedBall_zero_iff.1 z.2

theorem conj_mem_closedBall (z : closedBall (0 : ℂ) 1) : conj (z : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, RCLike.norm_conj]
  exact mem_closedBall_zero_iff.1 z.2

/-- The half turn of the closed unit disc. -/
def negDisk : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨-(z : ℂ), neg_mem_closedBall z⟩,
    Continuous.subtype_mk (by fun_prop) neg_mem_closedBall⟩

theorem coe_negDisk (z : closedBall (0 : ℂ) 1) : (negDisk z : ℂ) = -(z : ℂ) := rfl

/-- The reflection of the closed unit disc in the real axis. -/
def conjDisk : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨conj (z : ℂ), conj_mem_closedBall z⟩,
    Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val)
      conj_mem_closedBall⟩

theorem coe_conjDisk (z : closedBall (0 : ℂ) 1) : (conjDisk z : ℂ) = conj (z : ℂ) := rfl

/-- The closed unit disc folded onto its right half: the left half is pushed horizontally onto
the vertical diameter.  The image is the bigon between the unit circle and the imaginary axis on
the side of `1`. -/
def rightBigon : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => ((max (z : ℂ).re 0 : ℝ) : ℂ) + (z : ℂ).im * I, by fun_prop⟩

theorem rightBigon_apply (z : closedBall (0 : ℂ) 1) :
    rightBigon z = ((max (z : ℂ).re 0 : ℝ) : ℂ) + (z : ℂ).im * I := rfl

/-- The fold fixes the right half of the disc. -/
theorem rightBigon_of_re_nonneg {z : closedBall (0 : ℂ) 1} (h : 0 ≤ (z : ℂ).re) :
    rightBigon z = z := by
  rw [rightBigon_apply, max_eq_left h]
  exact Complex.re_add_im _

/-- The fold sends the left half of the disc into the imaginary axis. -/
theorem re_rightBigon_of_re_nonpos {z : closedBall (0 : ℂ) 1} (h : (z : ℂ).re ≤ 0) :
    (rightBigon z).re = 0 := by
  rw [rightBigon_apply, max_eq_right h]
  simp

/-- The mirror image of the fold in the imaginary axis: the image is the bigon between the unit
circle and the imaginary axis on the side of `-1`. -/
def leftBigon : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => -conj (rightBigon z), by fun_prop⟩

theorem leftBigon_apply (z : closedBall (0 : ℂ) 1) : leftBigon z = -conj (rightBigon z) := rfl

/-- The map of the closed unit disc to the circle `z ↦ exp (i π (1 + Im z))`, which is `1` at
`-i` and at `i` and winds every path from `-i` to `i` once around the circle. -/
def wind : C(closedBall (0 : ℂ) 1, Circle) :=
  ⟨fun z => Circle.exp (π * (1 + (z : ℂ).im)), by fun_prop⟩

theorem wind_apply (z : closedBall (0 : ℂ) 1) : wind z = Circle.exp (π * (1 + (z : ℂ).im)) := rfl

theorem wind_of_eq_neg_I {z : closedBall (0 : ℂ) 1} (h : (z : ℂ) = -I) : wind z = 1 := by
  rw [wind_apply, h]
  simp

theorem wind_of_eq_I {z : closedBall (0 : ℂ) 1} (h : (z : ℂ) = I) : wind z = 1 := by
  rw [wind_apply, h, show π * (1 + I.im) = 2 * π by rw [I_im]; ring]
  exact Circle.exp_two_pi

/-! ### Arcs of the circle are not deformed into one another -/

/-- Two paths of the circle that are homotopic with fixed ends have lifts to the line with the
same end, when the lifts start at the same point. -/
theorem apply_one_eq_of_homotopy_exp (Γ₀ Γ₁ : C(unitInterval, ℝ)) (h : Γ₀ 0 = Γ₁ 0)
    (F : C(unitInterval × unitInterval, Circle))
    (h0 : ∀ t t', F (t, 0) = F (t', 0)) (h1 : ∀ t t', F (t, 1) = F (t', 1))
    (hF0 : ∀ s, F (0, s) = Circle.exp (Γ₀ s)) (hF1 : ∀ s, F (1, s) = Circle.exp (Γ₁ s)) :
    Γ₀ 1 = Γ₁ 1 := by
  set γ₀ : C(unitInterval, Circle) := Circle.exp.comp Γ₀ with hγ₀
  set γ₁ : C(unitInterval, Circle) := Circle.exp.comp Γ₁ with hγ₁
  have H : γ₀.HomotopyRel γ₁ {0, 1} :=
    { toContinuousMap := F
      map_zero_left := hF0
      map_one_left := hF1
      prop' := by
        intro t s hs
        rcases hs with rfl | rfl
        · exact (h0 t 0).trans (hF0 0)
        · exact (h1 t 0).trans (hF0 1) }
  have e₀ : γ₀ 0 = Circle.exp (Γ₀ 0) := rfl
  have e₁ : γ₁ 0 = Circle.exp (Γ₀ 0) := by rw [h]; rfl
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ (Γ₀ 0) e₀ e₁
  have l₀ : Γ₀ = Circle.isCoveringMap_exp.liftPath γ₀ (Γ₀ 0) e₀ :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' e₀).2 ⟨rfl, rfl⟩
  have l₁ : Γ₁ = Circle.isCoveringMap_exp.liftPath γ₁ (Γ₀ 0) e₁ :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' e₁).2 ⟨rfl, h.symm⟩
  rw [← l₀, ← l₁] at key
  exact key

/-- Inside the unit circle the right arc is not homotopic to the left arc with the ends `-i` and
`i` fixed. -/
theorem not_exists_homotopy_rightArc_leftArc :
    ¬ ∃ G : C(unitInterval × unitInterval, ℂ), (∀ p, ‖G p‖ = 1) ∧ (∀ t, G (t, 0) = -I) ∧
      (∀ t, G (t, 1) = I) ∧
      (∀ s, G (0, s) = rightArc s) ∧ ∀ s, G (1, s) = leftArc s := by
  rintro ⟨G, hG, h0, h1, hr, hl⟩
  let F : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p => ⟨G p, mem_sphere_zero_iff_norm.2 (hG p)⟩, Continuous.subtype_mk G.continuous _⟩
  have key := apply_one_eq_of_homotopy_exp ⟨fun s : unitInterval => π * (s - 1 / 2), by fun_prop⟩
    ⟨fun s : unitInterval => -(π / 2) - π * s, by fun_prop⟩ (by simp; ring) F
    (fun t t' => Circle.ext ((h0 t).trans (h0 t').symm))
    (fun t t' => Circle.ext ((h1 t).trans (h1 t').symm))
    (fun s => Circle.ext (hr s)) (fun s => Circle.ext (hl s))
  simp only [ContinuousMap.coe_mk, Icc.coe_one] at key
  linarith [Real.pi_pos]

/-- In the circle, the image of the right arc under the winding map is a loop at `1` that is not
homotopic to the constant loop with fixed ends. -/
theorem not_exists_homotopy_const_wind :
    ¬ ∃ G : C(unitInterval × unitInterval, Circle), (∀ t, G (t, 0) = 1) ∧ (∀ t, G (t, 1) = 1) ∧
      (∀ s, G (0, s) = 1) ∧
      ∀ s, G (1, s) = wind (rightArc s) := by
  rintro ⟨G, h0, h1, hc, hw⟩
  have key := apply_one_eq_of_homotopy_exp ⟨fun _ : unitInterval => 0, by fun_prop⟩
    ⟨fun s : unitInterval => π * (1 + -Real.cos (π * s)), by fun_prop⟩ (by simp) G
    (fun t t' => (h0 t).trans (h0 t').symm) (fun t t' => (h1 t).trans (h1 t').symm)
    (fun s => by rw [hc]; simp)
    (fun s => by rw [hw, wind_apply, im_rightArc]; rfl)
  simp only [ContinuousMap.coe_mk, Icc.coe_one, mul_one, Real.cos_pi] at key
  linarith [Real.pi_pos]

end ModelDisk

end HeegaardFloer
