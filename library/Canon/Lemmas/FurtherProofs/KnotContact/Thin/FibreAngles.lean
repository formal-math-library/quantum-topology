/-
The fibre angle of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Covectors
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FibreAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricCurve
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Coordinates

/-!
# The fibre angle of a thin knot

Over the torus of a thin knot there are two frames: that of the coordinates, given by the covector
and the tangent, and that of the point of the quadric.  A complex number turns the one to the
other.  Its square is a polynomial in the two vectors.  Over the round circle with the angles `θ`
and `φ` it is `exp (i (θ - φ - π / 2))` times a number off the negative half line, and so it is over
each thin knot.  So the argument of the number itself is known up to a constant, and with it the
number of turns.

## Main result

* `KnotContact.Thin.eventually_exists_isFibreAngle`: thin knots have a fibre angle.
-/

open Filter Set Metric Quaternion
open Braid (IsConfLoop)
open Braid.ClosedBraid (cyl cyl_add_int_mul_two_pi)
open Complex (I exp arg slitPlane)
open scoped Topology RealInnerProductSpace Quaternion

noncomputable section

namespace KnotContact.Thin

/-- The quotient of the two complex numbers that give the frame of a point of the quadric. -/
private def ratio (x : Phase) : ℂ :=
  (quadricPoint x 0 + I * quadricPoint x 1) / (1 - quadricPoint x 2)

/-- The number that turns the frame `f` to that of a point of the quadric. -/
private def turn (f : sphere (0 : ℍ[ℝ]) 1) (x : Phase) : ℂ :=
  let u := star (f : ℍ[ℝ]) * spinorFrame (ratio x) 1
  u.re + u.imI * I

/-- Its square, up to a positive factor, in terms of the first two vectors `q` and `v` of the frame;
`g` is the quotient. -/
private def turnSq (g : ℂ) (q v : Space) : ℂ :=
  let w (i : Fin 3) : ℂ := v i + cross q v i * I
  (g ^ 2 + 1) * w 1 + I * (g ^ 2 - 1) * w 0 - 2 * I * g * w 2

/-- This square, compared with the angle `θ` round the axis and that of the covector. -/
private def offset (x : Phase) (v : Space) (θ : ℝ) : ℂ :=
  I * turnSq (ratio x) x.2 v * (⟪cyl (1, 0) θ, x.2⟫ + x.2 2 * I) * exp (-(θ * I))

/-- The quotient is a number other than zero, and the comparison has a continuous argument. -/
private def IsRegular (x : Phase) (v : Space) (θ : ℝ) : Prop :=
  quadricPoint x 0 + I * quadricPoint x 1 ≠ 0 ∧ quadricPoint x 2 ≠ 1 ∧ offset x v θ ∈ slitPlane

variable {x : Phase} {q v : Space} {θ φ : ℝ} {f : sphere (0 : ℍ[ℝ]) 1}

private theorem exp_mul_exp_neg (t : ℝ) : exp (t * I) * exp (-(t * I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- Conjugation by a unit quaternion is multiplicative. -/
private theorem conj_mul_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
  have h : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
    simp
  calc _ = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [h, mul_one]
        simp only [mul_assoc]

private theorem sq_eq_turnSq (hf : adPair f = (imQuat q, imQuat v)) (h : ⟪q, v⟫ = 0) (g : ℂ) :
    ((star (f : ℍ[ℝ]) * spinor g 1).re + (star (f : ℍ[ℝ]) * spinor g 1).imI * I : ℂ) ^ 2 =
      turnSq g q v := by
  have h1 : imQuat (cross q v) = imQuat q * imQuat v := by simpa using imQuat_turn h 0 1
  have h2 : imQuat v = f * ⟨0, 0, 1, 0⟩ * star (f : ℍ[ℝ]) := (congrArg Prod.snd hf).symm
  rw [show imQuat q = f * ⟨0, 1, 0, 0⟩ * star (f : ℍ[ℝ]) from (congrArg Prod.fst hf).symm, h2] at h1
  have key (p s i j a b : ℍ[ℝ]) (s₀ : s.re = g.re + 1) (s₁ : s.imI = g.im) (s₂ : s.imJ = 1 - g.re)
      (s₃ : s.imK = g.im) (i₀ : i.re = 0) (i₁ : i.imI = 1) (i₂ : i.imJ = 0) (i₃ : i.imK = 0)
      (j₀ : j.re = 0) (j₁ : j.imI = 0) (j₂ : j.imJ = 1) (j₃ : j.imK = 0)
      (ha : a = p * j * star p) (hb : b = p * (i * j) * star p) :
      ((star p * s).re + (star p * s).imI * I : ℂ) ^ 2 =
        (g ^ 2 + 1) * (a.imJ + b.imJ * I) + I * (g ^ 2 - 1) * (a.imI + b.imI * I) -
          2 * I * g * (a.imK + b.imK * I) := by
    subst ha hb
    apply Complex.ext <;>
      simp [sq, s₀, s₁, s₂, s₃, i₀, i₁, i₂, i₃, j₀, j₁, j₂, j₃] <;> ring
  exact key f (spinor g 1) _ _ (imQuat v) (imQuat (cross q v)) rfl (by simp [spinor]) rfl
    (by simp [spinor]) rfl rfl rfl rfl rfl rfl rfl rfl h2 (h1.trans (conj_mul_conj f _ _))

/-- The argument of the square. -/
private theorem IsRegular.exists_sq_eq (h : IsRegular x v θ) (hφ : HasAngle θ φ x.2)
    (hv : ⟪x.2, v⟫ = 0) (hf : adPair f = (imQuat x.2, imQuat v)) :
    ∃ R > 0, turn f x ^ 2 =
      (R : ℝ) * exp ((arg (offset x v θ) - Real.pi / 2 - φ + θ : ℝ) * I) := by
  obtain ⟨s, hs, h1, h2⟩ := hφ
  have h3 := sq_eq_turnSq hf hv (ratio x)
  have h4 : offset x v θ = I * turnSq (ratio x) x.2 v * (s * exp (φ * I)) * exp (-(θ * I)) := by
    rw [offset, h1, h2, Complex.exp_mul_I]
    push_cast
    ring
  have h5 := (Complex.norm_mul_exp_arg_mul_I (offset x v θ)).trans h4
  have h6 : exp ((arg (offset x v θ) - Real.pi / 2 - φ + θ : ℝ) * I) =
      exp (arg (offset x v θ) * I) * -I * exp (-(φ * I)) * exp (θ * I) := by
    rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h7 : turn f x = (‖spinor (ratio x) 1‖⁻¹ : ℝ) * ((star (f : ℍ[ℝ]) * spinor (ratio x) 1).re +
      (star (f : ℍ[ℝ]) * spinor (ratio x) 1).imI * I) := by
    rw [turn, coe_spinorFrame (.inr one_ne_zero), mul_smul_comm]
    generalize star (f : ℍ[ℝ]) * spinor (ratio x) 1 = u
    simp
    ring
  have h8 := norm_pos_iff.2 (spinor_ne_zero (g := ratio x) (.inr one_ne_zero))
  refine ⟨‖spinor (ratio x) 1‖⁻¹ ^ 2 * (‖offset x v θ‖ / s), mul_pos (pow_pos (inv_pos.2 h8) 2)
    (div_pos (norm_pos_iff.2 (Complex.slitPlane_ne_zero h.2.2)) hs), ?_⟩
  rw [h7, mul_pow, h3, h6]
  push_cast
  have h9 : (s : ℂ)⁻¹ * s = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne')
  generalize turnSq (ratio x) x.2 v = T at h5 ⊢
  generalize (‖spinor (ratio x) 1‖ : ℂ)⁻¹ = N
  linear_combination (N ^ 2 * (s : ℂ)⁻¹ * I * exp (-(φ * I)) * exp (θ * I)) * h5 +
    N ^ 2 * T * (Complex.I_sq + I ^ 2 * (exp (φ * I) * exp (-(φ * I)) *
      (exp (θ * I) * exp (-(θ * I))) * h9 + exp (θ * I) * exp (-(θ * I)) * exp_mul_exp_neg φ +
        exp_mul_exp_neg θ))

/-- The points over the round circle are regular. -/
private theorem isRegular_circle (hq : ‖q‖ = 1)
    (h : ⟪(!₂[-Real.sin θ, Real.cos θ, 0] : Space), q⟫ = 0) :
    IsRegular (cyl (1, 0) θ, q) !₂[-Real.sin θ, Real.cos θ, 0] θ := by
  have h1 := Real.sin_sq_add_cos_sq θ
  -- the covector and its point of the quadric
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, q = !₂[a * Real.cos θ, a * Real.sin θ, b] := by
    have h2 : q = !₂[q 0, q 1, q 2] := by
      ext i
      fin_cases i <;> rfl
    rw [h2, inner_vec] at h
    refine ⟨Real.cos θ * q 0 + Real.sin θ * q 1, q 2, ?_⟩
    ext i
    fin_cases i
    · change q 0 = (Real.cos θ * q 0 + Real.sin θ * q 1) * Real.cos θ
      linear_combination (-q 0) * h1 - Real.sin θ * h
    · change q 1 = (Real.cos θ * q 0 + Real.sin θ * q 1) * Real.sin θ
      linear_combination (-q 1) * h1 + Real.cos θ * h
    · rfl
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h2 := real_inner_self_eq_norm_sq (!₂[a * Real.cos θ, a * Real.sin θ, b] : Space)
    rw [hq, inner_vec] at h2
    linear_combination h2 - a ^ 2 * h1
  have ha : ⟪cyl (1, 0) θ, !₂[a * Real.cos θ, a * Real.sin θ, b]⟫ = a := by
    rw [cyl, inner_vec]
    linear_combination a * h1
  set q : Space := !₂[a * Real.cos θ, a * Real.sin θ, b]
  set c := √(1 + b ^ 2) with hc
  obtain ⟨w, hw⟩ : ∃ w, w = quadricPoint (cyl (1, 0) θ, q) := ⟨_, rfl⟩
  have hwi (i) : w i = c * q i + (cyl (1, 0) θ i - a * q i : ℝ) * I := by
    have h2 : direction (cyl (1, 0) θ, q) = q := by simp [direction, hq]
    have h3 : level (cyl (1, 0) θ, q) = a := by rw [level, h2, ha]
    have h4 : ‖foot (cyl (1, 0) θ, q)‖ ^ 2 = b ^ 2 := by
      have h5 : ‖cyl (1, 0) θ‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, cyl, inner_vec]
        linear_combination h1
      rw [foot, h3, h2, norm_sub_sq_real, inner_smul_right, ha, norm_smul, hq, h5,
        Real.norm_eq_abs, mul_one, sq_abs]
      linear_combination -hab
    rw [hw, quadricPoint, h4, foot, h3, h2]
    push_cast
    simp [c]
  -- the same in complex numbers
  have hc2 : c ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hcC : (c : ℂ) ^ 2 = 1 + b ^ 2 := mod_cast hc2
  have habC : (a : ℂ) ^ 2 + b ^ 2 = 1 := mod_cast hab
  have h1C := Complex.sin_sq_add_cos_sq θ
  have hE : exp (θ * I) = Complex.cos θ + Complex.sin θ * I := Complex.exp_mul_I _
  have hE' : exp (-(θ * I)) = Complex.cos θ - Complex.sin θ * I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul, sub_eq_add_neg]
  have hu : w 0 + I * w 1 = (c * a + b ^ 2 * I) * exp (θ * I) := by
    rw [hwi, hwi, hE]
    simp [q, cyl]
    linear_combination (-(Complex.cos θ * I + I ^ 2 * Complex.sin θ)) * habC
  have key : (c + b) * (a - b * I) * (1 - w 2) = c * a + b ^ 2 * I := by
    rw [hwi]
    simp [q, cyl]
    linear_combination (-(c + b) * a * b ^ 2) * Complex.I_sq + (c + b) * I * b * habC +
      (a * c + b ^ 2 * I - (c + b) * a) * hcC
  have h2 : (c * a + b ^ 2 * I : ℂ) ≠ 0 := by
    refine left_ne_zero_of_mul_eq_one (b := (c * a - b ^ 2 * I : ℂ)) ?_
    linear_combination a ^ 2 * hcC + (1 + b ^ 2) * habC - b ^ 4 * Complex.I_sq
  have h3 : 1 - w 2 ≠ 0 := right_ne_zero_of_mul (key.trans_ne h2)
  rw [IsRegular, offset, ratio, ← hw]
  refine ⟨hu ▸ mul_ne_zero h2 (Complex.exp_ne_zero _), fun h4 => h3 (by rw [h4, sub_self]), ?_⟩
  -- the comparison
  have h4 : (w 0 + I * w 1) / (1 - w 2) = (c + b) * (a - b * I) * exp (θ * I) := by
    rw [div_eq_iff h3, hu]
    linear_combination (-exp (θ * I)) * key
  have h5 (g : ℂ) : turnSq g q !₂[-Real.sin θ, Real.cos θ, 0] =
      (1 + b) * g ^ 2 * exp (-(θ * I)) + (1 - b) * exp (θ * I) + 2 * a * g := by
    rw [hE, hE', turnSq]
    simp [q, cross, crossProduct]
    linear_combination (-b * Complex.cos θ * g ^ 2 + b * Complex.cos θ - 2 * a * g) *
      Complex.I_sq - 2 * a * g * I ^ 2 * h1C
  have h6 : I * turnSq ((w 0 + I * w 1) / (1 - w 2)) q !₂[-Real.sin θ, Real.cos θ, 0] *
      (a + b * I) * exp (-(θ * I)) = (b * ((1 + b) * (c + b) ^ 2 - (1 - b)) : ℝ) +
        (a * ((1 + b) * (c + b) ^ 2 + (1 - b) + 2 * (c + b)) : ℝ) * I := by
    have h7 : ((a : ℂ) + b * I) * (a - b * I) = 1 := by
      linear_combination habC - b ^ 2 * Complex.I_sq
    have h8 := exp_mul_exp_neg θ
    rw [h4, h5]
    push_cast
    generalize exp (θ * I) = E at h8 ⊢
    generalize exp (-(θ * I)) = E' at h8 ⊢
    generalize (c + b : ℂ) = l
    linear_combination I * l ^ 2 * (1 + b) * (a - b * I) * ((E * E') ^ 2 * h7 + (E * E' + 1) * h8) +
      I * (1 - b) * (a + b * I) * h8 + 2 * I * a * l * (E * E' * h7 + h8) +
        (b * (1 - b) - b * (1 + b) * l ^ 2) * Complex.I_sq
  have h7 : 0 < c + b := by nlinarith [Real.sqrt_nonneg (1 + b ^ 2)]
  rw [ha, show q 2 = b from rfl, h6, Complex.mem_slitPlane_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_add, add_zero]
  by_cases ha0 : a = 0
  · obtain rfl | rfl : b = 1 ∨ b = -1 := mul_self_eq_one_iff.1 (by simpa [ha0, sq] using hab)
    · exact .inl (by nlinarith)
    · exact .inl (by norm_num)
  · have h8 := abs_le.1 (abs_le_of_sq_le_sq (by linarith [sq_nonneg a] : b ^ 2 ≤ 1 ^ 2) zero_le_one)
    have h9 : 0 ≤ (1 + b) * (c + b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    exact .inr (mul_ne_zero ha0 (ne_of_gt (by linarith)))

private theorem continuousAt_ratio (hx : x.2 ≠ 0) (h : quadricPoint x 2 ≠ 1) :
    ContinuousAt ratio x := by
  have hw (i : Fin 3) : ContinuousAt (fun y => quadricPoint y i) x :=
    continuousAt_pi.1 (continuousAt_quadricPoint hx) i
  exact ((hw 0).add (continuousAt_const.mul (hw 1))).div (continuousAt_const.sub (hw 2))
    (sub_ne_zero.2 h.symm)

private theorem continuousAt_offset (hx : x.2 ≠ 0) (h : quadricPoint x 2 ≠ 1) :
    ContinuousAt (fun y : Phase × Space × ℝ => offset y.1 y.2.1 y.2.2) (x, v, θ) := by
  have h1 : ContinuousAt (fun y : Phase × Space × ℝ => ratio y.1) (x, v, θ) :=
    ContinuousAt.comp (f := Prod.fst) (g := ratio) (continuousAt_ratio hx h) continuousAt_fst
  have h2 : Continuous fun y : Phase × Space × ℝ => cyl (1, 0) y.2.2 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
  simp only [offset, turnSq, cross, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val]
  fun_prop

/-- Near a regular point all points are regular. -/
private theorem IsRegular.eventually (h : IsRegular x v θ) (hx : x.2 ≠ 0) :
    ∀ᶠ y : Phase × Space × ℝ in 𝓝 (x, v, θ), IsRegular y.1 y.2.1 y.2.2 := by
  have hw (i : Fin 3) : ContinuousAt (fun y : Phase × Space × ℝ => quadricPoint y.1 i) (x, v, θ) :=
    ContinuousAt.comp (f := Prod.fst) (g := fun y => quadricPoint y i)
      (continuousAt_pi.1 (continuousAt_quadricPoint hx) i) continuousAt_fst
  filter_upwards [((hw 0).add (continuousAt_const.mul (hw 1))).eventually_ne h.1,
    (hw 2).eventually_ne h.2.1, (continuousAt_offset hx h.2.1).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds h.2.2)] with y h1 h2 h3 using ⟨h1, h2, h3⟩

/-- The length of the second vector does not matter. -/
private theorem IsRegular.smul (h : IsRegular x v θ) {c : ℝ} (hc : 0 < c) :
    IsRegular x (c • v) θ := by
  have h1 : offset x (c • v) θ = c * offset x v θ := by
    simp [offset, turnSq, cross, crossProduct]
    ring
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h1, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact h.2.2.imp (mul_pos hc) (mul_ne_zero hc.ne')

/-- A continuous function whose square has a continuous argument has half of it and a constant. -/
private theorem exists_argument {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {F : X → ℂ}
    {τ : X → ℝ} (hF : Continuous F) (hτ : Continuous τ)
    (h : ∀ a, ∃ R > 0, F a ^ 2 = (R : ℝ) * exp ((2 * τ a : ℝ) * I)) :
    ∃ η : ℝ, ∀ a, ∃ R > 0, F a = (R : ℝ) * exp ((τ a + η : ℝ) * I) := by
  let c (a : X) : ℂ := F a * exp (-(τ a * I))
  have hc : Continuous fun a => (c a).re := by fun_prop
  have h1 (a) : (c a).re ≠ 0 ∧ F a = (c a).re * exp (τ a * I) := by
    obtain ⟨R, hR, h2⟩ := h a
    have h3 := exp_mul_exp_neg (τ a)
    have h4 : c a ^ 2 = R := by
      rw [mul_pow, h2, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, two_mul, add_mul,
        Complex.exp_add]
      linear_combination R * (exp (τ a * I) * exp (-(τ a * I)) + 1) * h3
    have h5 := congrArg Complex.re h4
    have h6 := congrArg Complex.im h4
    rw [sq, Complex.mul_re, Complex.ofReal_re] at h5
    rw [sq, Complex.mul_im, Complex.ofReal_im] at h6
    have h7 : (c a).re ≠ 0 := fun h8 => by
      rw [h8] at h5
      nlinarith [mul_self_nonneg (c a).im]
    have h8 : (c a).im = 0 :=
      (mul_eq_zero.1 (by linarith : (c a).re * (c a).im = 0)).resolve_left h7
    refine ⟨h7, ?_⟩
    rw [show ((c a).re : ℂ) = c a from Complex.ext rfl h8.symm]
    linear_combination (-F a) * h3
  by_cases h2 : ∃ a, (c a).re ≤ 0
  · refine ⟨Real.pi, fun a => ⟨-(c a).re, neg_pos.2 (not_le.1 fun h3 => ?_), ?_⟩⟩
    · obtain ⟨b, hb⟩ := mem_range_of_exists_le_of_exists_ge hc h2 ⟨a, h3⟩
      exact (h1 b).1 hb
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_neg,
        mul_neg_one, neg_mul_neg]
      exact (h1 a).2
  · exact ⟨0, fun a => ⟨(c a).re, not_le.1 fun h3 => h2 ⟨a, h3⟩, by rw [add_zero]; exact (h1 a).2⟩⟩

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The points over a thin knot are regular. -/
private theorem eventually_isRegular (h : IsConfLoop ρ r z) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ (i : Fin n) (t : ℝ) (q : Space), ‖q‖ = 1 →
      ⟪deriv (point r z ε i) t, q⟫ = 0 →
        IsRegular (point r z ε i t, q) (deriv (point r z ε i) t) t := by
  have key (i : Fin n) : ∀ᶠ ε : ℝ in 𝓝 0, ∀ y ∈ Icc 0 (2 * Real.pi) ×ˢ sphere (0 : Space) 1,
      ⟪deriv (point r z ε i) y.1, y.2⟫ = 0 →
        IsRegular (point r z ε i y.1, y.2) (deriv (point r z ε i) y.1) y.1 := by
    have hr := (h.contDiff_r i).continuous
    have hz := (h.contDiff_z i).continuous
    have hr' := (h.contDiff_r i).continuous_deriv (by simp)
    have hz' := (h.contDiff_z i).continuous_deriv (by simp)
    have hp : Continuous fun y : ℝ × ℝ × Space => point r z y.1 i y.2.1 :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
    have hd : Continuous fun y : ℝ × ℝ × Space => deriv (point r z y.1 i) y.2.1 := by
      simp only [(hasDerivAt_point h _ i _).deriv]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
        fin_cases j <;> simp <;> fun_prop)
    refine (isCompact_Icc.prod (isCompact_sphere 0 1)).eventually_forall_of_forall_eventually
      fun y hy => ?_
    by_cases h0 : ⟪deriv (point r z 0 i) y.1, y.2⟫ = 0
    · have h1 : deriv (point r z 0 i) y.1 = !₂[-Real.sin y.1, Real.cos y.1, 0] := by
        rw [(hasDerivAt_point h 0 i y.1).deriv]
        simp
      have h2 : Tendsto (fun y : ℝ × ℝ × Space =>
          ((point r z y.1 i y.2.1, y.2.2), deriv (point r z y.1 i) y.2.1, y.2.1)) (𝓝 (0, y))
          (𝓝 ((cyl (1, 0) y.1, y.2), !₂[-Real.sin y.1, Real.cos y.1, 0], y.1)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp [h1, point])
      have h3 : ‖y.2‖ = 1 := mem_sphere_zero_iff_norm.1 hy.2
      exact (h2.eventually ((isRegular_circle h3 (h1 ▸ h0)).eventually
        (norm_ne_zero_iff.1 (by simp [h3])))).mono fun _ h _ => h
    · filter_upwards [(hd.inner continuous_snd.snd).continuousAt.eventually_ne h0] with y hy h1
      exact absurd h1 hy
  filter_upwards [eventually_all.2 key] with ε hε i t q hq h0
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
  rw [zero_add, zsmul_eq_mul] at hk
  have h1 : point r z ε i = fun t => point r z ε ((ρ ^ (-k)) i) (t + k * (2 * Real.pi)) := by
    funext t
    rw [point_add h, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  have h2 : exp (-((t + k * (2 * Real.pi) : ℝ) * I)) = exp (-(t * I)) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by push_cast; ring⟩
  rw [h1, deriv_comp_add_const (point r z ε ((ρ ^ (-k)) i)) (k * (2 * Real.pi)) t] at h0 ⊢
  have h3 := hε _ (t + k * (2 * Real.pi), q) ⟨Ico_subset_Icc_self hk, by simpa using hq⟩ h0
  rwa [IsRegular, offset, h2, cyl_add_int_mul_two_pi] at h3

/-- **The fibre angle of a thin knot.**  It grows by `(n - e - 1) / 2` turns once along the knot, if
the angle of the covector grows by `e` turns. -/
theorem eventually_exists_isFibreAngle (h : IsConfLoop ρ r z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ e : ℤ, (∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (e * A 0 - A 1)) →
        ∃ (κ : ℤ) (γ : ℝ × ℝ → ℝ), 2 * κ = n - e - 1 ∧ S.IsFibreAngle κ γ := by
  filter_upwards [nhdsWithin_le_nhds (eventually_isRegular h)] with ε hε K p i₀ hK S Θ hΘ hA e he
  have hT (s : ℝ) := isUnitPair_unitTangent S.isSeifertNormal s
  -- the points of the torus are regular
  set x : ℝ × ℝ → Phase := fun a => torusPoint K S.normal a.1 a.2
  have hx (a) : ‖(x a).2‖ = 1 := norm_tangent (hT a.1) a.2
  have hxT (a) : ⟪(x a).2, unitTangent K a.1⟫ = 0 := by
    simp only [x, torusPoint, inner_add_left, real_inner_smul_left, (hT a.1).2.2, mul_zero,
      zero_add]
    rw [real_inner_comm, (inner_self_cross _ _).1, mul_zero]
  have hR (a) : IsRegular (x a) (unitTangent K a.1) (n * a.1) := by
    have h1 : deriv (K 0) a.1 = (n : ℝ) • deriv (point r z ε i₀) (n * a.1) := by
      rw [← deriv_comp_mul_left, ← funext hK]
    have h2 := hxT a
    rw [unitTangent, h1, smul_smul] at h2 ⊢
    have h3 : 0 < ‖(n : ℝ) • deriv (point r z ε i₀) (n * a.1)‖⁻¹ * n :=
      mul_pos (inv_pos.2 (norm_pos_iff.2 (h1 ▸ K.deriv_ne_zero 0 a.1))) (Nat.cast_pos.2 i₀.pos)
    have h4 := (hε i₀ (n * a.1) (x a).2 (hx a) (by
      rwa [real_inner_smul_right, mul_eq_zero, or_iff_right h3.ne', real_inner_comm] at h2)).smul h3
    rwa [← hK] at h4
  -- everything is continuous
  have hx0 (a) : (x a).2 ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have hxc : Continuous x := S.isSeifertNormal.continuous_torusPoint
  have hTc : Continuous (unitTangent K) := by
    have h1 := (K.contDiff 0).continuous_deriv (by simp)
    exact (h1.norm.inv₀ fun s => norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)).smul h1
  set L : ℝ × ℝ → ℂ := fun a => offset (x a) (unitTangent K a.1) (n * a.1)
  have hL : Continuous L := continuous_iff_continuousAt.2 fun a =>
    ContinuousAt.comp (f := fun a : ℝ × ℝ => (x a, unitTangent K a.1, n * a.1))
      (continuousAt_offset (hx0 a) (hR a).2.1) (by fun_prop)
  set g : ℝ × ℝ → sphere (0 : ℍ[ℝ]) 1 := fun a => spinorFrame (ratio (x a)) 1
  have hF : Continuous fun a => turn (S.frame a) (x a) := by
    have h1 : Continuous g := continuous_iff_continuousAt.2 fun a =>
      ContinuousAt.comp (f := fun a : ℝ × ℝ => (ratio (x a), (1 : ℂ)))
        (continuousAt_spinorFrame (.inr one_ne_zero)) (((continuousAt_ratio (hx0 a) (hR a).2.1).comp
          hxc.continuousAt).prodMk continuousAt_const)
    have h2 : Continuous fun a => star (S.frame a : ℍ[ℝ]) * g a :=
      (continuous_subtype_val.comp S.isTorusFrame.continuous).star.mul
        (continuous_subtype_val.comp h1)
    exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp h2)).add
      ((Complex.continuous_ofReal.comp (Quaternion.continuous_imI.comp h2)).mul continuous_const)
  set τ : ℝ × ℝ → ℝ := fun a => (arg (L a) - Real.pi / 2 - Θ ![a.1, a.2, 0] + n * a.1) / 2 with hτd
  have hτ : Continuous τ := by
    have h1 : Continuous fun a => arg (L a) := continuous_iff_continuousAt.2 fun a =>
      ContinuousAt.comp (f := L) (Complex.continuousAt_arg (hR a).2.2) hL.continuousAt
    fun_prop
  -- the third coordinate
  obtain ⟨η, hη⟩ := exists_argument hF hτ fun a => by
    obtain ⟨R, hR', h1⟩ :=
      (hR a).exists_sq_eq (hA ![a.1, a.2, 0]) (hxT a) (S.isTorusFrame.adPair_eq a)
    exact ⟨R, hR', h1.trans (by rw [hτd, mul_div_cancel₀ _ two_ne_zero])⟩
  have hγ (a : ℝ × ℝ) : S.HasCoordinates (x a) (g a) ![a.1, a.2, τ a + η - (a.1 + a.2) / 2] := by
    obtain ⟨R, hR', h1⟩ := hη a
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h3
    refine .inr ⟨?_, (isNearest_iff (T := S.frame a) (t := τ a + η) ?_).2 ⟨R, hR', ?_, ?_⟩⟩
    · exact Prod.ext rfl (by simp [unitCovector, hx, x])
    · refine congrArg (S.frame a * halfTurn ·) ?_
      simp
      ring
    · exact (by simp [turn, g] : _ = (turn (S.frame a) (x a)).re).trans h2
    · exact (by simp [turn, g] : _ = (turn (S.frame a) (x a)).im).trans h3
  -- its turns
  have hxp (a : ℝ × ℝ) (i j : ℤ) : x (a.1 + i * (2 * Real.pi), a.2 + j * (2 * Real.pi)) = x a :=
    (S.isSeifertNormal.torusPoint_eq_iff.2 ⟨i, j, by ring, by ring⟩).symm
  have hLp (a : ℝ × ℝ) (i j : ℤ) : L (a.1 + i * (2 * Real.pi), a.2 + j * (2 * Real.pi)) = L a := by
    have h1 : unitTangent K (a.1 + i * (2 * Real.pi)) = unitTangent K a.1 := by
      rw [unitTangent, (periodic_velocity K).int_mul i]
      rfl
    have h2 : n * (a.1 + i * (2 * Real.pi)) = n * a.1 + (n * i : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    have h3 : exp (-((n * a.1 + (n * i : ℤ) * (2 * Real.pi) : ℝ) * I)) =
        exp (-((n * a.1 : ℝ) * I)) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨-(n * i), by push_cast; ring⟩
    simp only [L]
    rw [hxp, h1, h2, offset, h3, cyl_add_int_mul_two_pi]
    rfl
  have hγp (a : ℝ × ℝ) (i j : ℤ) : τ (a.1 + i * (2 * Real.pi), a.2 + j * (2 * Real.pi)) + η -
      (a.1 + i * (2 * Real.pi) + (a.2 + j * (2 * Real.pi))) / 2 =
        τ a + η - (a.1 + a.2) / 2 + Real.pi * (n - e - 1) * i := by
    have h1 : ![a.1 + i * (2 * Real.pi), a.2 + j * (2 * Real.pi), 0] =
        ![a.1, a.2, 0] + turns ![i, j, 0] := by
      ext l
      fin_cases l <;> simp [turns, mul_comm]
    simp only [τ]
    rw [hLp, h1, he]
    simp
    ring
  have h1 := hγ ((0 : ℝ × ℝ).1 + (1 : ℤ) * (2 * Real.pi), (0 : ℝ × ℝ).2 + (0 : ℤ) * (2 * Real.pi))
  simp only [g, hxp] at h1
  obtain ⟨A, hA⟩ := (hγ 0).exists_turns h1
  have hκ : (2 * A 2 : ℝ) = n - e - 1 := by
    have h2 := congrFun hA 2
    have h3 := hγp 0 1 0
    simp [turns] at h2 h3
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  refine ⟨A 2, fun a => τ a + η - (a.1 + a.2) / 2, by exact_mod_cast hκ, by fun_prop, fun a => ?_,
    fun a => ?_, fun a w hw => ?_⟩
  · have h2 := hγp a 1 0
    simp at h2 ⊢
    linear_combination h2 - Real.pi * hκ
  · simpa using hγp a 0 1
  · rw [hw]
    exact ⟨(hR a).1, (hR a).2.1, hγ a⟩

end KnotContact.Thin

end
