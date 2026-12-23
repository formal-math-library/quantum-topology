/-
Ovals and their partners in a row of corners.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.FirstStageData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Beads: ovals and their partners

The arcs of the profile of a row of corners are the upper arcs of ovals `t + 1 = cos s`,
`cos x = (3 cos² s - 1) / 2`.  Each oval gets a partner of the other kind, a thin curve around a
point of its lower arc, which meets nothing else.  A finite family of ovals whose neighbours have
their width as distance gives, together with the partners, a `CornerLayout`.

## Main results

* `FarFloer.Sutured.Bead.nonempty_cornerLayout`: a row of beads under a dip gives a layout.
* `FarFloer.Sutured.Bead.nonempty_cornerLayout_univ`: the layout over an end without lines.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff ComplexConjugate

namespace FarFloer.Sutured

namespace Bead

/-- The angle, in half periods of the row, along an oval (`true`) or a partner (`false`). -/
def angle (oval : Bool) (s : ℝ) : ℝ :=
  bif oval then 2 * arcsin (√3 / 2 * sin s) else π / 6 + π / 12 * sin s

/-- The depth along an oval (`true`) or a partner (`false`). -/
def depth (oval : Bool) (s : ℝ) : ℝ :=
  bif oval then (cos s - 1) / 8
  else (-√(1 / 3 + 2 / 3 * cos (angle false s)) - 1) / 8 + cos s / 16

/-- The oval or partner with centre `m` and width `w` in the coordinates of a band. -/
def shape (m w : ℝ) (oval : Bool) (s : ℝ) : ℂ :=
  (depth oval s : ℂ) + ((m + w / π * angle oval s : ℝ) : ℂ) * Complex.I

@[simp] theorem shape_re (m w : ℝ) (b : Bool) (s : ℝ) : (shape m w b s).re = depth b s := by
  simp [shape]

@[simp] theorem shape_im (m w : ℝ) (b : Bool) (s : ℝ) :
    (shape m w b s).im = m + w / π * angle b s := by
  simp [shape]

theorem mul_sin_mem (s : ℝ) :
    √3 / 2 * sin s ∈ Ioo (-1 : ℝ) 1 ∧ (√3 / 2 * sin s) ^ 2 = 3 / 4 * sin s ^ 2 := by
  have h : (√3 / 2 * sin s) ^ 2 = 3 / 4 * sin s ^ 2 := by
    rw [mul_pow, div_pow, sq_sqrt (by norm_num)]; ring
  exact ⟨abs_lt.1 ((abs_lt_iff_mul_self_lt.2 (by nlinarith [sin_sq_le_one s])).trans_le
    (abs_one (α := ℝ)).le), h⟩

theorem abs_angle_true (s : ℝ) : |angle true s| ≤ 2 * π / 3 := by
  have h3 : 0 ≤ √3 / 2 := by positivity
  have hm : arcsin (√3 / 2) = π / 3 := by
    rw [← sin_pi_div_three, arcsin_sin] <;> linarith [pi_pos]
  have h1 := monotone_arcsin (mul_le_of_le_one_right h3 (sin_le_one s))
  have h2 := monotone_arcsin (show -(√3 / 2) ≤ √3 / 2 * sin s by
    nlinarith [neg_one_le_sin s])
  rw [arcsin_neg] at h2
  simp only [angle, cond_true, abs_le]
  constructor <;> linarith

theorem angle_false_mem (s : ℝ) : angle false s ∈ Icc (π / 12) (π / 4) := by
  simp only [angle, cond_false, mem_Icc]
  constructor <;> nlinarith [neg_one_le_sin s, sin_le_one s, pi_pos]

theorem abs_angle (b : Bool) (s : ℝ) : |angle b s| ≤ 2 * π / 3 := by
  cases b
  · rw [abs_le]
    constructor <;> linarith [(angle_false_mem s).1, (angle_false_mem s).2, pi_pos]
  · exact abs_angle_true s

theorem cos_angle_true (s : ℝ) : 1 / 3 + 2 / 3 * cos (angle true s) = cos s ^ 2 := by
  obtain ⟨hm, hsq⟩ := mul_sin_mem s
  rw [angle, cond_true, cos_two_mul, cos_sq', sin_arcsin hm.1.le hm.2.le, hsq,
    sin_sq s]
  ring

theorem half_le_sqrt (s : ℝ) : 1 / 2 ≤ √(1 / 3 + 2 / 3 * cos (angle false s)) := by
  have h := angle_false_mem s
  have := cos_nonneg_of_mem_Icc (x := angle false s) ⟨by linarith [h.1, pi_pos],
    by linarith [h.2, pi_pos]⟩
  exact le_sqrt_of_sq_le (by linarith)

theorem cos_angle_false_le (s : ℝ) : √(1 / 3 + 2 / 3 * cos (angle false s)) ≤ 1 :=
  sqrt_le_one.2 (by linarith [cos_le_one (angle false s)])

theorem neg_lt_depth (b : Bool) (s : ℝ) : -(3 / 8) < depth b s := by
  have h := cos_angle_false_le s
  have := neg_one_le_cos s
  cases b <;> simp only [depth, cond_true, cond_false] <;> linarith

theorem depth_le (b : Bool) (s : ℝ) : depth b s ≤ cornerTop (angle b s) / 8 := by
  cases b
  · have h := half_le_sqrt s
    simp only [depth, cond_false, cornerTop]
    linarith [cos_le_one s]
  · simp only [depth, cond_true, cornerTop, cos_angle_true, sqrt_sq_eq_abs]
    linarith [le_abs_self (cos s)]

/-- Each point of the profile over half a period on either side lies on the oval. -/
theorem exists_top {x : ℝ} (hx : |x| ≤ π / 2) :
    ∃ s, depth true s = cornerTop x / 8 ∧ angle true s = x := by
  have h3 : (0 : ℝ) < √3 := by positivity
  set y := 2 / √3 * sin (x / 2) with hy
  have hy2 : y ^ 2 = 2 / 3 * (1 - cos x) := by
    rw [show cos x = cos (2 * (x / 2)) by ring_nf, cos_two_mul, hy, mul_pow, div_pow,
      sq_sqrt (by norm_num), sin_sq]
    ring
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc (abs_le.1 hx)
  have hy1 : y ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one y).1 (by linarith))
  refine ⟨arcsin y, ?_, ?_⟩
  · rw [depth, cond_true, cos_arcsin, cornerTop, hy2]
    ring_nf
  · rw [angle, cond_true, sin_arcsin hy1.1 hy1.2, hy,
      show √3 / 2 * (2 / √3 * sin (x / 2)) = sin (x / 2) by field_simp,
      arcsin_sin] <;> linarith [abs_le.1 hx, pi_pos]

theorem contDiff_angle (b : Bool) : ContDiff ℝ ∞ (angle b) := by
  cases b
  · exact contDiff_const.add (contDiff_const.mul contDiff_sin)
  · refine contDiff_const.mul (contDiff_iff_contDiffAt.2 fun s => ?_)
    have h := (mul_sin_mem s).1
    exact (contDiffAt_arcsin h.1.ne' h.2.ne : ContDiffAt ℝ ∞ arcsin (√3 / 2 * sin s)).comp s
      (f := fun u => √3 / 2 * sin u) (contDiff_const.mul contDiff_sin).contDiffAt

theorem contDiff_depth (b : Bool) : ContDiff ℝ ∞ (depth b) := by
  cases b
  · refine ((ContDiff.sqrt (contDiff_const.add (contDiff_const.mul
      (contDiff_cos.comp (contDiff_angle false)))) fun s => ?_).neg.sub contDiff_const
      |>.div_const _).add (contDiff_cos.div_const _)
    have := half_le_sqrt s
    intro h
    simp only [Function.comp] at h
    rw [h, sqrt_zero] at this
    linarith
  · exact (contDiff_cos.sub contDiff_const).div_const _

theorem periodic_shape (m w : ℝ) (b : Bool) : Periodic (shape m w b) (2 * π) := fun s => by
  cases b <;> simp [shape, depth, angle]

theorem contDiff_shape (m w : ℝ) (b : Bool) : ContDiff ℝ ∞ (shape m w b) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_depth b)).add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul (contDiff_angle b)))).mul contDiff_const)

theorem deriv_shape (m w : ℝ) (b : Bool) (s : ℝ) :
    (deriv (shape m w b) s).re = deriv (depth b) s ∧
      (deriv (shape m w b) s).im = w / π * deriv (angle b) s := by
  have hd := ((contDiff_depth b).differentiable (by simp) s).hasDerivAt
  have ha :=
    (((contDiff_angle b).differentiable (by simp) s).hasDerivAt.const_mul (w / π)).const_add m
  rw [show deriv (shape m w b) s = _ from
    (hd.ofReal_comp.add (ha.ofReal_comp.mul_const Complex.I)).deriv]
  simp

theorem deriv_depth_true (s : ℝ) : deriv (depth true) s = -sin s / 8 :=
  (((hasDerivAt_cos s).sub_const 1).div_const 8).deriv

theorem deriv_angle_true (s : ℝ) :
    deriv (angle true) s = √3 * cos s / √(1 - 3 / 4 * sin s ^ 2) := by
  obtain ⟨h, hsq⟩ := mul_sin_mem s
  have ha : HasDerivAt arcsin (1 / √(1 - (√3 / 2 * sin s) ^ 2)) (√3 / 2 * sin s) :=
    hasDerivAt_arcsin h.1.ne' h.2.ne
  rw [show deriv (angle true) s = _ from
    ((ha.comp s (h := fun u => √3 / 2 * sin u)
      ((hasDerivAt_sin s).const_mul (√3 / 2))).const_mul 2).deriv, hsq]
  ring

theorem deriv_angle_true_ne_zero {s : ℝ} (hs : cos s ≠ 0) : deriv (angle true) s ≠ 0 := by
  rw [deriv_angle_true]
  exact div_ne_zero (mul_ne_zero (by positivity) hs)
    (sqrt_ne_zero'.2 (by nlinarith [sin_sq_le_one s]))

theorem deriv_false_of_cos_eq_zero {s : ℝ} (hs : cos s = 0) :
    deriv (angle false) s = 0 ∧ deriv (depth false) s = -sin s / 16 := by
  have ha : HasDerivAt (angle false) 0 s := by
    have := ((hasDerivAt_sin s).const_mul (π / 12)).const_add (π / 6)
    rwa [hs, mul_zero] at this
  have hq : 1 / 3 + 2 / 3 * cos (angle false s) ≠ 0 := fun h => by
    have := half_le_sqrt s; rw [h, sqrt_zero] at this; linarith
  have hd := ((((((hasDerivAt_cos (angle false s)).comp s ha).const_mul (2 / 3)).const_add
    (1 / 3)).sqrt hq).neg.sub_const 1 |>.div_const 8).add ((hasDerivAt_cos s).div_const 16)
  refine ⟨ha.deriv, ?_⟩
  rw [show deriv (depth false) s = _ from hd.deriv]
  ring

theorem deriv_false_of_cos_ne_zero {s : ℝ} (hs : cos s ≠ 0) : deriv (angle false) s ≠ 0 := by
  rw [show deriv (angle false) s = _ from
    (((hasDerivAt_sin s).const_mul (π / 12)).const_add (π / 6)).deriv]
  exact mul_ne_zero (by positivity) hs

theorem sin_ne_zero_of_cos_eq_zero {s : ℝ} (hs : cos s = 0) : sin s ≠ 0 := fun h => by
  simpa [hs, h] using sin_sq_add_cos_sq s

theorem deriv_shape_ne_zero {m w : ℝ} (hw : 0 < w) (b : Bool) (s : ℝ) :
    deriv (shape m w b) s ≠ 0 := fun h => by
  obtain ⟨hr, hi⟩ := deriv_shape m w b s
  rw [h, Complex.zero_re] at hr
  rw [h, Complex.zero_im, eq_comm, mul_eq_zero] at hi
  have hi' := hi.resolve_left (by positivity)
  cases b
  · have hs : cos s = 0 := not_not.1 fun hs => deriv_false_of_cos_ne_zero hs hi'
    rw [(deriv_false_of_cos_eq_zero hs).2] at hr
    exact sin_ne_zero_of_cos_eq_zero hs (by linarith)
  · have hs : cos s = 0 := not_not.1 fun hs => deriv_angle_true_ne_zero hs hi'
    rw [deriv_depth_true] at hr
    exact sin_ne_zero_of_cos_eq_zero hs (by linarith)

theorem exp_eq_exp_of {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    Circle.exp s = Circle.exp t :=
  Subtype.ext (Complex.ext (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using hc)
    (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using hs))

/-- An oval, and a partner, is embedded. -/
theorem exp_eq_of_eq {b : Bool} {s t : ℝ} (hd : depth b s = depth b t)
    (ha : angle b s = angle b t) : Circle.exp s = Circle.exp t := by
  cases b
  · refine exp_eq_exp_of ?_ ?_
    · simp only [depth, cond_false, ha] at hd; linarith
    · simp only [angle, cond_false, add_right_inj] at ha
      exact mul_left_cancel₀ (by positivity) ha
  · refine exp_eq_exp_of ?_ ?_
    · simp only [depth, cond_true] at hd; linarith
    · simp only [angle, cond_true, mul_right_inj' (two_ne_zero' ℝ)] at ha
      exact mul_left_cancel₀ (by positivity) (arcsin_inj (mul_sin_mem s).1.1.le
        (mul_sin_mem s).1.2.le (mul_sin_mem t).1.1.le (mul_sin_mem t).1.2.le |>.1 ha)

/-- Neighbouring ovals cross transversally. -/
theorem cross_oval {s t : ℝ} (hd : depth true s = depth true t)
    (ha : |angle true s - angle true t| = π) :
    deriv (depth true) s * deriv (angle true) t -
      deriv (angle true) s * deriv (depth true) t ≠ 0 := by
  have hc : cos s = cos t := by simp only [depth, cond_true] at hd; linarith
  have hq : sin s ^ 2 = sin t ^ 2 := by rw [sin_sq, sin_sq, hc]
  have hst : sin t = -sin s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hq with h | h
    · simp only [angle, cond_true, h, sub_self, abs_zero] at ha
      exact absurd ha pi_pos.ne
    · linarith
  have hs : cos s ≠ 0 := fun h => by
    have hh := cos_angle_true s
    simp only [angle, cond_true, hst, mul_neg, arcsin_neg] at ha hh
    rw [show 2 * arcsin (√3 / 2 * sin s) - -(2 * arcsin (√3 / 2 * sin s)) =
      2 * (2 * arcsin (√3 / 2 * sin s)) by ring, abs_mul, abs_two] at ha
    rw [← cos_abs, show |2 * arcsin (√3 / 2 * sin s)| = π / 2 by linarith, cos_pi_div_two,
      h] at hh
    norm_num at hh
  have hn : sin s ≠ 0 := fun h => by
    have ht : sin t = 0 := by rw [hst, h, neg_zero]
    simp [angle, h, ht] at ha
    exact pi_pos.ne ha
  rw [deriv_depth_true, deriv_depth_true, deriv_angle_true, deriv_angle_true, ← hq, ← hc, hst]
  have hD : √(1 - 3 / 4 * sin s ^ 2) ≠ 0 := sqrt_ne_zero'.2 (by nlinarith [sin_sq_le_one s])
  rw [show -sin s / 8 * (√3 * cos s / √(1 - 3 / 4 * sin s ^ 2)) -
    √3 * cos s / √(1 - 3 / 4 * sin s ^ 2) * (- -sin s / 8) =
    -(√3 * cos s / √(1 - 3 / 4 * sin s ^ 2)) * sin s / 4 by ring]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero (by positivity) hs) hD))
    hn) (by norm_num)

/-- An oval crosses its partner transversally. -/
theorem cross_partner {s t : ℝ} (hd : depth true t = depth false s)
    (ha : angle true t = angle false s) :
    deriv (depth true) t * deriv (angle false) s -
      deriv (angle true) t * deriv (depth false) s ≠ 0 := by
  have hsq := cos_angle_true t
  rw [ha] at hsq
  have hh := half_le_sqrt s
  simp only [depth, cond_true, cond_false, hsq, sqrt_sq_eq_abs] at hd hh
  have hs : cos s = 0 ∧ cos t ≠ 0 := by
    rcases abs_choice (cos t) with h | h <;> rw [h] at hd hh
    · constructor <;> linarith [cos_le_one s]
    · constructor <;> linarith
  obtain ⟨hA, hD⟩ := deriv_false_of_cos_eq_zero hs.1
  rw [hA, mul_zero, zero_sub, neg_ne_zero, hD]
  exact mul_ne_zero (deriv_angle_true_ne_zero hs.2)
    (div_ne_zero (neg_ne_zero.2 (sin_ne_zero_of_cos_eq_zero hs.1)) (by norm_num))

theorem exists_meet : ∃ t s, depth true t = depth false s ∧ angle true t = angle false s := by
  obtain ⟨t, hd, ha⟩ := exists_top (x := π / 4) (by rw [abs_of_pos] <;> linarith [pi_pos])
  have hs : angle false (π / 2) = π / 4 := by simp [angle]; ring
  refine ⟨π - t, π / 2, ?_, ?_⟩
  · simp only [depth, cond_true, cornerTop] at hd
    simp only [depth, cond_true, cond_false, hs, cos_pi_sub, cos_pi_div_two]
    linarith
  · rw [hs, ← ha]
    simp [angle, sin_pi_sub]

theorem conj_deriv_shape_mul (m m' w : ℝ) (b b' : Bool) (s t : ℝ) :
    (conj (deriv (shape m w b) s) * deriv (shape m' w b') t).im =
      w / π * (deriv (depth b) s * deriv (angle b') t -
        deriv (angle b) s * deriv (depth b') t) := by
  obtain ⟨h1, h2⟩ := deriv_shape m w b s
  obtain ⟨h3, h4⟩ := deriv_shape m' w b' t
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, h1, h2, h3, h4]
  ring

variable {ι : Type*}

/-- The position of the beads: distinct ones are far apart or are neighbours of the other kind. -/
def IsRow (m w : ι → ℝ) (kind : ι → Bool) : Prop :=
  ∀ i i' (k : ℤ), (i = i' ∧ k = 0) ∨ w i + w i' ≤ |m i - m i' + k * (2 * π)| ∨
    (kind i ≠ kind i' ∧ w i = w i' ∧ |m i - m i' + k * (2 * π)| = w i)

/-- Where two beads meet they are one bead, or neighbouring ovals. -/
theorem IsRow.samePoint {m w : ι → ℝ} {kind : ι → Bool} (hrow : IsRow m w kind)
    (hw : ∀ i, 0 < w i) {i i' : ι} {b b' : Bool} {s t : ℝ}
    (h : SamePoint (shape (m i) (w i) b s) (shape (m i') (w i') b' t)) :
    depth b s = depth b' t ∧ ((i = i' ∧ angle b s = angle b' t) ∨
      (kind i ≠ kind i' ∧ w i = w i' ∧ b = true ∧ b' = true ∧ |angle b s - angle b' t| = π)) := by
  obtain ⟨hd, he⟩ := h
  simp only [shape_re] at hd
  simp only [shape_im, Circle.exp_eq_exp] at he
  obtain ⟨k, hk⟩ := he
  refine ⟨hd, ?_⟩
  have hπ := pi_pos
  rcases hrow i i' (-k) with ⟨rfl, hk0⟩ | hfar | ⟨hkind, hww, habs⟩
  · refine Or.inl ⟨rfl, ?_⟩
    rw [neg_eq_zero] at hk0
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero, add_right_inj] at hk
    exact mul_left_cancel₀ (div_ne_zero (hw i).ne' hπ.ne') hk
  · exfalso
    push_cast at hfar
    rw [show m i - m i' + -k * (2 * π) = w i' / π * angle b' t - w i / π * angle b s by linarith]
      at hfar
    have key : ∀ (j : ι) (c : Bool) (u : ℝ), |w j / π * angle c u| ≤ 2 / 3 * w j := fun j c u => by
      rw [abs_mul, abs_div, abs_of_pos (hw j), abs_of_pos hπ]
      calc w j / π * |angle c u| ≤ w j / π * (2 * π / 3) :=
            mul_le_mul_of_nonneg_left (abs_angle c u) (div_nonneg (hw j).le hπ.le)
        _ = 2 / 3 * w j := by field_simp
    linarith [abs_sub (w i' / π * angle b' t) (w i / π * angle b s), key i b s, key i' b' t,
      hw i, hw i']
  · push_cast at habs
    rw [show m i - m i' + -k * (2 * π) = w i' / π * angle b' t - w i / π * angle b s by linarith,
      ← hww, ← mul_sub, abs_mul, abs_div, abs_of_pos (hw i), abs_of_pos hπ, abs_sub_comm,
      div_mul_eq_mul_div, div_eq_iff hπ.ne', mul_right_inj' (hw i).ne'] at habs
    refine Or.inr ⟨hkind, hww, ?_, ?_, habs⟩
    · by_contra hb
      rw [Bool.not_eq_true] at hb
      subst hb
      have := angle_false_mem s
      rcases (abs_eq hπ.le).1 habs with h | h <;>
        linarith [abs_le.1 (abs_angle b' t), this.1, this.2]
    · by_contra hb
      rw [Bool.not_eq_true] at hb
      subst hb
      have := angle_false_mem t
      rcases (abs_eq hπ.le).1 habs with h | h <;>
        linarith [abs_le.1 (abs_angle b s), this.1, this.2]

/-- A row of beads under a dip gives a layout. -/
theorem nonempty_cornerLayout [Finite ι] {line : Bool → Finset ℝ} {inside : Set ℝ} {m w : ι → ℝ}
    {kind : ι → Bool} (hw : ∀ i, 0 < w i) (hrow : IsRow m w kind)
    (hline : ∀ i c, ∀ a ∈ line c, ∀ k : ℤ,
      (a + k * (2 * π) = m i ∧ c = !kind i) ∨ w i ≤ |a + k * (2 * π) - m i|)
    {G : ℝ → ℝ → ℝ} (hG : IsDip G) (hG0 : ∀ c, ∀ a ∈ line c, G 0 a = 0)
    (hunder : ∀ i x, |x| ≤ 2 * π / 3 → cornerTop x ≤ G 0 (m i + w i / π * x))
    (hcover : ∀ θ ∈ closure inside, ∃ i, ∃ x, ∃ k : ℤ, |x| ≤ π / 2 ∧
      m i + w i / π * x = θ + k * (2 * π) ∧ G 0 θ = cornerTop x) :
    Nonempty (CornerLayout line inside) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨⟨G, hG, hG0, n,
    fun c j => shape (m (e.symm j)) (w (e.symm j)) (decide (kind (e.symm j) = c)),
    fun c j => periodic_shape _ _ _, fun c j => contDiff_shape _ _ _,
    fun c j => deriv_shape_ne_zero (hw _) _, fun c j s => ?_, fun c j j' s t h => ?_,
    fun j j' s t h => ?_, fun c c' j s a ha h => ?_, fun j => ?_, fun θ hθ => ?_⟩⟩
  · rw [shape_re, shape_im]
    exact ⟨neg_lt_depth _ _, (depth_le _ _).trans
      (div_le_div_of_nonneg_right (hunder _ _ (abs_angle _ _)) (by norm_num))⟩
  · obtain ⟨hd, ⟨hij, ha⟩ | ⟨hk, -, h1, h2, -⟩⟩ := hrow.samePoint hw h
    · obtain rfl := e.symm.injective hij
      exact ⟨rfl, exp_eq_of_eq hd ha⟩
    · simp only [decide_eq_true_eq] at h1 h2
      exact absurd (h1.trans h2.symm) hk
  · obtain ⟨hd, ⟨hij, ha⟩ | ⟨-, hww, h1, h2, ha⟩⟩ := hrow.samePoint hw h
    · obtain rfl := e.symm.injective hij
      rw [conj_deriv_shape_mul]
      refine mul_ne_zero (div_ne_zero (hw _).ne' pi_ne_zero) ?_
      cases hk : kind (e.symm j)
      · simp only [hk, decide_true, reduceCtorEq, decide_false] at hd ha ⊢
        exact cross_partner hd ha
      · simp only [hk, decide_true, reduceCtorEq, decide_false] at hd ha ⊢
        intro h0
        exact cross_partner hd.symm ha.symm (by linarith)
    · rw [h1, h2] at hd ha ⊢
      rw [← hww, conj_deriv_shape_mul]
      exact mul_ne_zero (div_ne_zero (hw _).ne' pi_ne_zero) (cross_oval hd ha)
  · rw [shape_im] at h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    rcases hline (e.symm j) c' a ha k with ⟨he, hc'⟩ | hfar
    · have h0 : angle (decide (kind (e.symm j) = c)) s = 0 := by
        have : w (e.symm j) / π * angle (decide (kind (e.symm j) = c)) s = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (div_ne_zero (hw _).ne' pi_ne_zero)
      rcases eq_or_ne (kind (e.symm j)) c with hc | hc
      · refine ⟨hc'.trans (by rw [hc]), ?_⟩
        rw [(deriv_shape _ _ _ _).2]
        simp only [hc, decide_true] at h0 ⊢
        refine mul_ne_zero (div_ne_zero (hw _).ne' pi_ne_zero) (deriv_angle_true_ne_zero ?_)
        intro hcos
        have := cos_angle_true s
        rw [h0, hcos, cos_zero] at this
        norm_num at this
      · simp only [hc, decide_false] at h0
        linarith [(angle_false_mem s).1, pi_pos]
    · exfalso
      rw [← hk, add_sub_cancel_left, abs_mul, abs_div, abs_of_pos (hw _), abs_of_pos pi_pos,
        div_mul_eq_mul_div, le_div_iff₀ pi_pos] at hfar
      nlinarith [abs_angle (decide (kind (e.symm j) = c)) s, hw (e.symm j), pi_pos]
  · obtain ⟨t, s, hd, ha⟩ := exists_meet
    cases hk : kind (e.symm j)
    · exact ⟨t, s, by simp [hd], by simp [ha]⟩
    · exact ⟨s, t, by simp [hd], by simp [ha]⟩
  · obtain ⟨i, x, k, hx, he, hGθ⟩ := hcover θ hθ
    obtain ⟨s, hd, ha⟩ := exists_top hx
    refine ⟨kind i, e i, s, ?_, ?_⟩
    · simp [hd, hGθ]
    · simp only [shape_im, Equiv.symm_apply_apply, decide_true, ha, he, Circle.exp_eq_exp]
      exact ⟨k, rfl⟩

/-- Over a whole end without lines: four ovals of alternate kinds. -/
theorem nonempty_cornerLayout_univ {line : Bool → Finset ℝ} (h : ∀ c, line c = ∅) :
    Nonempty (CornerLayout line (univ : Set ℝ)) := by
  have hπ := pi_pos
  have hper : ∀ (s x : ℝ) (k : ℤ),
      cornerProfile s (2 * (x + k * (π / 2))) = cornerProfile s (2 * x) := fun s x k =>
    by rw [← cornerProfile_periodic s (2 * x) k]; ring_nf
  refine nonempty_cornerLayout (ι := Fin 4) (m := fun j => (j : ℝ) * (π / 2))
    (w := fun _ => π / 2) (kind := fun j => decide ((j : ℕ) % 2 = 0)) (fun _ => by positivity)
    ?_ (fun i c a ha => by simp [h c] at ha) (G := fun s θ => cornerProfile s (2 * θ))
    ?_ (fun c a ha => by simp [h c] at ha) ?_ ?_
  · intro j j' k
    have he : (j : ℝ) * (π / 2) - (j' : ℝ) * (π / 2) + k * (2 * π) =
        ((((j : ℕ) : ℤ) - (j' : ℕ) + 4 * k : ℤ) : ℝ) * (π / 2) := by push_cast; ring
    simp only [he, abs_mul, abs_of_pos (show (0 : ℝ) < π / 2 by positivity), ← Int.cast_abs]
    set q : ℤ := ((j : ℕ) : ℤ) - (j' : ℕ) + 4 * k with hq
    have := j.isLt; have := j'.isLt
    rcases lt_trichotomy |q| 1 with hlt | heq | hgt
    · have : q = 0 := by rwa [Int.abs_lt_one_iff] at hlt
      exact Or.inl ⟨Fin.ext (by omega), by omega⟩
    · refine Or.inr (Or.inr ⟨?_, trivial, by rw [heq]; simp⟩)
      rw [ne_eq, decide_eq_decide]
      have := (abs_eq (zero_le_one' ℤ)).1 heq
      omega
    · refine Or.inr (Or.inl ?_)
      have : (2 : ℝ) ≤ (|q| : ℤ) := by exact_mod_cast hgt
      nlinarith
  · have hg : Continuous fun v : ℝ × ℝ => (v.1, 2 * v.2) :=
      continuous_fst.prodMk (continuous_const.mul continuous_snd)
    have hc := continuous_cornerProfile.comp' hg
    refine ⟨hc, fun w hw => ?_, fun s θ => ?_,
      fun s s' θ h0 h1 => cornerProfile_mono h0 h1 _, fun θ => cornerProfile_one _, fun θ => ?_⟩
    · exact (contDiffAt_cornerProfile (w := (w.1, 2 * w.2)) hw.ne').comp w
        (f := fun v : ℝ × ℝ => (v.1, 2 * v.2))
        (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd))
    · show cornerProfile s (2 * (θ + 2 * π)) = cornerProfile s (2 * θ)
      rw [← hper s θ 4]
      push_cast
      ring_nf
    · have key : ∀ y : ℝ, 0 ≤ y → (1 / 2 : ℝ) ≤ √(1 / 3 + 2 / 3 * y) := fun y hy =>
        le_sqrt_of_sq_le (by linarith)
      show -1 < cornerProfile 0 (2 * θ)
      unfold cornerProfile
      linarith [key _ (sqrt_nonneg (cos (2 * θ) ^ 2 + (0 : ℝ) ^ 2 * sin (2 * θ) ^ 2))]
  · intro j x hx
    show cornerTop x ≤ cornerProfile 0 (2 * (((j : ℕ) : ℝ) * (π / 2) + π / 2 / π * x))
    rw [show ((j : ℕ) : ℝ) * (π / 2) + π / 2 / π * x = x / 2 + ((j : ℕ) : ℤ) * (π / 2) by
      push_cast; field_simp; ring, hper, show 2 * (x / 2) = x by ring]
    exact cornerTop_le_cornerProfile 0 x
  · intro θ _
    obtain ⟨z, hz⟩ : ∃ z : ℤ, |θ - z * (π / 2)| ≤ π / 4 := by
      refine ⟨round (θ / (π / 2)), ?_⟩
      have := abs_sub_round (θ / (π / 2))
      rw [show θ - round (θ / (π / 2)) * (π / 2) = (θ / (π / 2) - round (θ / (π / 2))) * (π / 2) by
        field_simp, abs_mul, abs_of_pos (show (0 : ℝ) < π / 2 by positivity)]
      nlinarith
    refine ⟨⟨(z % 4).toNat, by omega⟩, 2 * (θ - z * (π / 2)), -(z / 4), ?_, ?_, ?_⟩
    · rw [abs_mul, abs_two]; linarith
    · have h1 : (((z % 4).toNat : ℕ) : ℝ) = z - 4 * ((z / 4 : ℤ) : ℝ) := by
        have : (((z % 4).toNat : ℕ) : ℤ) = z - 4 * (z / 4) := by omega
        exact_mod_cast this
      simp only [h1]
      push_cast
      field_simp
      ring
    · rw [← cornerProfile_zero (by rw [abs_mul, abs_two]; linarith),
        show θ - z * (π / 2) = θ + ((-z : ℤ) : ℝ) * (π / 2) by push_cast; ring, hper]

end Bead

end FarFloer.Sutured

end
