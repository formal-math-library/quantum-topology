/-
Switches of the level curves at a vertex.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.Local
import Canon.Lemmas.Knot.RectSurface.Surface.VertexFrame
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The level curves at a vertex

The square of the vertex coordinate `t + i s` is a real polynomial in the first coordinate with a
simple root at the vertex.  So on a small level near the vertex `t s` has the sign of the side of
the level, its height changes strictly, and the small level curves switch once in each quadrant
(`Knot.SpineModel.exists_isLocallySwitched_vertex`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ η : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ}

/-- On the model the square of a vertex coordinate is a polynomial in the first coordinate. -/
theorem vertexCoord_mul_self (k : ℕ) {q : ℂ × ℂ} (hq : q ∈ curve g a) :
    vertexCoord k q * vertexCoord k q = (-1) ^ k * poly g a q.1 := by
  rw [← mem_curve.1 hq, vertexCoord, mul_mul_mul_comm, ← mul_pow, neg_mul_neg, I_mul_I]
  ring

theorem contDiff_poly (g : ℕ) (a : ℕ → ℝ) : ContDiff ℂ ω (poly g a) := by
  unfold poly
  exact contDiff_prod fun j _ => contDiff_id.sub contDiff_const

theorem poly_root_eq_zero (hk : k < 2 * g) : poly g a (a (k + 1) : ℂ) = 0 := by
  rw [poly_eq hk, sub_self, mul_zero, zero_mul]

/-- The polynomial that is the square of a vertex coordinate is real on the real axis. -/
theorem im_neg_one_pow_mul_poly (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    ((-1 : ℂ) ^ k * poly g a (x : ℂ)).im = 0 := by
  have e : (-1 : ℂ) ^ k * poly g a (x : ℂ) =
      (((-1 : ℝ) ^ k * ∏ j ∈ Finset.range (2 * g + 1), (x - a j) : ℝ) : ℂ) := by
    rw [poly]
    push_cast
    rfl
  rw [e, ofReal_im]

/-- The derivative at the vertex of that polynomial is negative. -/
theorem exists_deriv_neg_one_pow_mul_poly (hr : IsRoots g a) (hk : k < 2 * g) :
    ∃ R : ℝ, R < 0 ∧
      deriv (fun x : ℂ => (-1) ^ k * poly g a x) (a (k + 1) : ℂ) = (R : ℂ) := by
  obtain ⟨s, hs, hsh⟩ := exists_sheet_ofReal hr hk
    (x := a (k + 1)) ⟨(hr.lt k.lt_succ_self hk).le, le_rfl⟩
  have hmem : ((a (k + 1) : ℝ) : ℂ) ∈ domain g a k :=
    mem_domain_of_re hr hk ⟨by simpa using (hr.lt k.lt_succ_self hk).le, by simp⟩
  have hprod : ∏ j ∈ others g k, (((a (k + 1) : ℝ) : ℂ) - a j) = -((-1) ^ k * (s : ℂ) ^ 2) := by
    have h := sheet_mul_self hk hmem
    rw [hsh, mul_mul_mul_comm, ← mul_pow, I_mul_I] at h
    linear_combination h
  refine ⟨-((a (k + 1) - a k) * s ^ 2),
    neg_neg_of_pos (mul_pos (sub_pos.2 (hr.lt k.lt_succ_self hk)) (pow_pos hs 2)), ?_⟩
  set c : ℂ := ((a (k + 1) : ℝ) : ℂ) with hc
  have hF : (fun x : ℂ => (-1) ^ k * poly g a x) =
      fun x : ℂ => (x - c) * ((-1) ^ k * ((x - a k) * ∏ j ∈ others g k, (x - a j))) := by
    funext x
    rw [poly_eq hk]
    ring
  have hG : DifferentiableAt ℂ
      (fun x : ℂ => (-1) ^ k * ((x - a k) * ∏ j ∈ others g k, (x - a j))) c := by fun_prop
  rw [hF]
  refine (((hasDerivAt_id c).sub_const c).mul hG.hasDerivAt).deriv.trans ?_
  simp only [id_eq, sub_self, zero_mul, add_zero, one_mul, hprod]
  rw [hc]
  push_cast
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination (-((a (k + 1) : ℂ) - a k) * (s : ℂ) ^ 2) * h1

/-- Near the vertex that polynomial has an imaginary part of sign opposite to that of its
argument. -/
theorem eventually_im_mul_im_neg (hr : IsRoots g a) (hk : k < 2 * g) :
    ∀ᶠ x in 𝓝 (a (k + 1) : ℂ), x.im ≠ 0 →
      x.im * ((-1 : ℂ) ^ k * poly g a x).im < 0 := by
  set c := a (k + 1) with hc
  set F : ℂ → ℂ := fun x => (-1) ^ k * poly g a x with hF
  obtain ⟨R, hR, hd⟩ := exists_deriv_neg_one_pow_mul_poly hr hk
  have hFs : ContDiff ℂ ω F := contDiff_const.mul (contDiff_poly g a)
  have hcont : ContinuousAt (deriv F) (c : ℂ) :=
    ((hFs.of_le (m := 1) (by simp)).continuous_deriv le_rfl).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((continuous_re.continuousAt.comp hcont).eventually
      (eventually_lt_nhds (show (deriv F (c : ℂ)).re < 0 by rw [hd, ofReal_re]; exact hR)))
  filter_upwards [Metric.ball_mem_nhds _ hε] with x hx him
  have hdG : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (F ((x.re : ℂ) + y * I)).im)
      (deriv F ((x.re : ℂ) + y * I)).re y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (x.re : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x.re : ℂ)
    have h2 := ((hFs.differentiable (by simp)) _).hasDerivAt.comp_of_eq y h1 rfl
    refine (imCLM.hasFDerivAt.comp_hasDerivAt y h2).congr_deriv ?_
    simp
  have hin : ∀ y ∈ uIcc 0 x.im, ((x.re : ℂ) + y * I) ∈ Metric.ball (c : ℂ) ε := fun y hy => by
    rw [Metric.mem_ball, dist_eq] at hx ⊢
    refine lt_of_le_of_lt ?_ hx
    have hyx : |y| ≤ |x.im| := by simpa using abs_sub_left_of_mem_uIcc hy
    rw [norm_def, norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    nlinarith [abs_mul_abs_self y, abs_mul_abs_self x.im, abs_nonneg y, abs_nonneg x.im]
  have h0 : (F ((x.re : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
    simp only [ofReal_zero, zero_mul, add_zero, hF]
    exact im_neg_one_pow_mul_poly g a k x.re
  have hval : (F ((x.re : ℂ) + ((x.im : ℝ) : ℂ) * I)).im = (F x).im := by rw [re_add_im]
  have hanti : StrictAntiOn (fun y : ℝ => (F ((x.re : ℂ) + y * I)).im) (uIcc 0 x.im) := by
    refine strictAntiOn_of_deriv_neg (convex_uIcc _ _)
      (fun y _ => (hdG y).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [(hdG y).deriv]
    exact hball (hin y (interior_subset hy))
  show x.im * (F x).im < 0
  rcases him.lt_or_gt with hneg | hpos
  · have h : (F ((x.re : ℂ) + ((0 : ℝ) : ℂ) * I)).im < (F ((x.re : ℂ) + (x.im : ℂ) * I)).im :=
      hanti right_mem_uIcc left_mem_uIcc hneg
    rw [h0, hval] at h
    exact mul_neg_of_neg_of_pos hneg h
  · have h : (F ((x.re : ℂ) + (x.im : ℂ) * I)).im < (F ((x.re : ℂ) + ((0 : ℝ) : ℂ) * I)).im :=
      hanti left_mem_uIcc right_mem_uIcc hpos
    rw [h0, hval] at h
    exact mul_neg_of_pos_of_neg hpos h

/-- The imaginary part of a point of a level curve in polar form. -/
theorem im_cosh_add_mul_I (v φ : ℝ) : (cosh ((v : ℂ) + φ * I)).im = Real.sinh v * Real.sin φ := by
  rw [cosh_add, cosh_mul_I, sinh_mul_I]
  simp [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]

/-- The quadrant of a mark is read from either of its numbers. -/
theorem eq_of_offsetX_eq {sx sy sx' sy' : Bool} (h : offsetX True sx sy = offsetX True sx' sy') :
    sx = sx' ∧ sy = sy' := by
  cases sx <;> cases sy <;> cases sx' <;> cases sy' <;> first
    | exact ⟨rfl, rfl⟩
    | norm_num [offsetX] at h

/-- A velocity whose square root is followed: where the real part of a number is not the larger,
the imaginary part of `P / (2 W)` does not vanish if `P` is nearly real. -/
theorem im_ne_zero_of_two_mul_mul_eq {W V P : ℂ} (h : 2 * W * V = P) (hP : |P.im| < |P.re|)
    (hW : |W.re| < |W.im|) : V.im ≠ 0 := fun h0 => by
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, h0] at h1 h2
  ring_nf at h1 h2
  rw [← h1, ← h2] at hP
  simp only [abs_mul, abs_two] at hP
  nlinarith [mul_le_mul_of_nonneg_left hW.le (abs_nonneg V.re)]

theorem re_ne_zero_of_two_mul_mul_eq {W V P : ℂ} (h : 2 * W * V = P) (hP : |P.im| < |P.re|)
    (hW : |W.im| < |W.re|) : V.re ≠ 0 := fun h0 => by
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, h0] at h1 h2
  ring_nf at h1 h2
  rw [← h1, ← h2] at hP
  simp only [abs_neg, abs_mul, abs_two] at hP
  nlinarith [mul_le_mul_of_nonneg_left hW.le (abs_nonneg V.im)]

/-- The square of the modulus orders the two parts. -/
theorem re_mul_self_pos_iff {W : ℂ} : 0 < (W * W).re ↔ |W.im| < |W.re| := by
  rw [mul_re, sub_pos, ← sq_lt_sq]
  ring_nf

/-- At a vertex the directions of the two circles do not vanish. -/
theorem IsRectilinear.vertex_axes_ne_zero (h : IsRectilinear g a δ d r) (hr : IsRoots g a)
    (hδ : 0 ≤ δ) (hk : k + 1 < 2 * g) : d.A k 0 ≠ 0 ∧ d.B k 1 ≠ 0 := by
  obtain ⟨q, hq⟩ := h.window_fst k hk π (near_pi hδ k)
  obtain ⟨q', hq'⟩ := h.window_snd k hk 0 (near_zero hδ k)
  obtain ⟨-, t, -, hd, -⟩ := h.exists_fst_frame hr hδ hk
  obtain ⟨-, t', -, hd', -⟩ := h.exists_snd_frame hr hδ hk
  have h1 := (h.rail k (by omega)).deriv_horizontal q π hq
  have h2 := (h.rail (k + 1) hk).deriv_vertical q' 0 hq'
  rw [hd, PiLp.smul_apply, smul_eq_mul] at h1
  rw [hd', PiLp.smul_apply, smul_eq_mul] at h2
  exact ⟨fun e => by simp [e] at h1, fun e => by simp [e] at h2⟩

/-- The components at a vertex: the two directions are along the first two axes, the third vector
points downwards. -/
structure IsVertexFrame (d : SpineData) (k : ℕ) : Prop where
  a_one : d.A k 1 = 0
  a_two : d.A k 2 = 0
  b_zero : d.B k 0 = 0
  b_two : d.B k 2 = 0
  d_zero : d.D k 0 = 0
  d_one : d.D k 1 = 0
  p_two : d.p k 2 = 0
  d_two : d.D k 2 < 0
  a_zero : d.A k 0 ≠ 0
  b_one : d.B k 1 ≠ 0

theorem IsRectilinear.isVertexFrame (h : IsRectilinear g a δ d r) (hr : IsRoots g a)
    (hl : IsLevelled g a d r) (hδ : 0 ≤ δ) (hk : k + 1 < 2 * g) : IsVertexFrame d k := by
  obtain ⟨hA1, hA2⟩ := h.axis_A k hk
  obtain ⟨hB0, hB2⟩ := h.axis_B k hk
  obtain ⟨hD0, hD1⟩ := h.axis_D k hk
  obtain ⟨hp2, hD2⟩ := hl.axis k hk
  obtain ⟨hA0, hB1⟩ := h.vertex_axes_ne_zero hr hδ hk
  exact ⟨hA1, hA2, hB0, hB2, hD0, hD1, hp2, hD2, hA0, hB1⟩

/-- Along a level curve in polar form the square of a vertex coordinate has this velocity. -/
def vertexSpeed (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (v φ : ℝ) : ℂ :=
  deriv (fun x => (-1) ^ k * poly g a x) (cosh ((v : ℂ) + φ * I)) * (I * sinh ((v : ℂ) + φ * I))

theorem hasDerivAt_poly_cosh (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (v φ : ℝ) :
    HasDerivAt (fun φ : ℝ => (-1) ^ k * poly g a (cosh ((v : ℂ) + φ * I)))
      (vertexSpeed g a k v φ) φ := by
  have hF : Differentiable ℂ (fun x => (-1 : ℂ) ^ k * poly g a x) :=
    ((contDiff_poly g a).differentiable (by simp)).const_mul _
  have h1 : HasDerivAt (fun φ : ℝ => (v : ℂ) + φ * I) I φ := by
    simpa using ((hasDerivAt_id φ).ofReal_comp.mul_const I).const_add (v : ℂ)
  have h2 := (Complex.hasDerivAt_cosh ((v : ℂ) + φ * I)).comp_of_eq φ h1 rfl
  refine ((hF _).hasDerivAt.comp_of_eq φ h2 rfl).congr_deriv ?_
  simp only [vertexSpeed, Function.comp_apply]
  ring

/-- `ρ` is the radius of a box about the vertex, in polar coordinates, in which that velocity is
nearly a positive number. -/
structure IsVertexRadius (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  le_left : ρ ≤ Real.arccos (a (k + 1))
  le_right : ρ ≤ π - Real.arccos (a (k + 1))
  speed : ∀ v φ : ℝ, |v| < ρ → |φ - Real.arccos (a (k + 1))| < ρ →
    |(vertexSpeed g a k v φ).im| < (vertexSpeed g a k v φ).re

theorem IsVertexRadius.sin_pos {ρ φ : ℝ} (hρ : IsVertexRadius g a k ρ)
    (hφ : |φ - Real.arccos (a (k + 1))| < ρ) : 0 < Real.sin φ := by
  have h := abs_lt.1 hφ
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hρ.le_left]) (by linarith [hρ.le_right])

theorem IsVertexRadius.strictMonoOn {ρ v : ℝ} (hρ : IsVertexRadius g a k ρ) (hv : |v| < ρ) :
    StrictMonoOn (fun φ : ℝ => ((-1) ^ k * poly g a (cosh ((v : ℂ) + φ * I))).re)
      (Metric.ball (Real.arccos (a (k + 1))) ρ) := by
  have hd : ∀ x, HasDerivAt (fun φ : ℝ => ((-1) ^ k * poly g a (cosh ((v : ℂ) + φ * I))).re)
      (vertexSpeed g a k v x).re x := fun x =>
    reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_poly_cosh g a k v x)
  refine strictMonoOn_of_deriv_pos (convex_ball _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  exact lt_of_le_of_lt (abs_nonneg _)
    (hρ.speed v x hv (by simpa [Real.dist_eq] using interior_subset hx))

/-- A vertex lies strictly between the ends. -/
theorem abs_root_lt_one (hr : IsRoots g a) (hk : k + 1 < 2 * g) : |a (k + 1)| < 1 :=
  abs_lt.2 ⟨hr.left ▸ hr.lt k.succ_pos (by omega), hr.right ▸ hr.lt hk le_rfl⟩

theorem cos_arccos_root (hr : IsRoots g a) (hk : k + 1 < 2 * g) :
    Real.cos (Real.arccos (a (k + 1))) = a (k + 1) :=
  Real.cos_arccos (abs_lt.1 (abs_root_lt_one hr hk)).1.le (abs_lt.1 (abs_root_lt_one hr hk)).2.le

theorem exists_isVertexRadius (hr : IsRoots g a) (hk : k + 1 < 2 * g) :
    ∃ ρ, IsVertexRadius g a k ρ := by
  obtain ⟨R, hR, hd⟩ := exists_deriv_neg_one_pow_mul_poly hr (k := k) (by omega)
  set φ₀ := Real.arccos (a (k + 1)) with hφ₀
  obtain ⟨hc1, hc2⟩ := abs_lt.1 (abs_root_lt_one hr hk)
  have hφI : φ₀ ∈ Ioo 0 π := ⟨Real.arccos_pos.2 hc2, Real.arccos_lt_pi.2 hc1⟩
  have hsin : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi hφI.1 hφI.2
  have hc : Continuous fun p : ℝ × ℝ => vertexSpeed g a k p.1 p.2 := by
    have hF : ContDiff ℂ ω fun x => (-1 : ℂ) ^ k * poly g a x :=
      contDiff_const.mul (contDiff_poly g a)
    have h1 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I := by fun_prop
    exact (((hF.of_le (m := 1) (by simp)).continuous_deriv le_rfl).comp
      (Complex.continuous_cosh.comp h1)).mul
      (continuous_const.mul (Complex.continuous_sinh.comp h1))
  have h0 : vertexSpeed g a k 0 φ₀ = ((-(R * Real.sin φ₀) : ℝ) : ℂ) := by
    have hx0 : cosh (((0 : ℝ) : ℂ) + φ₀ * I) = (a (k + 1) : ℂ) := by
      rw [ofReal_zero, zero_add, cosh_mul_I, ← ofReal_cos, cos_arccos_root hr hk]
    rw [vertexSpeed, hx0, hd, ofReal_zero, zero_add, sinh_mul_I]
    push_cast
    linear_combination (R : ℂ) * sin (φ₀ : ℂ) * I_mul_I
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), φ₀),
      |(vertexSpeed g a k p.1 p.2).im| < (vertexSpeed g a k p.1 p.2).re := by
    refine ContinuousAt.eventually_lt ?_ ?_ ?_
    · exact (continuous_im.comp hc).abs.continuousAt
    · exact (continuous_re.comp hc).continuousAt
    · dsimp only
      rw [h0, ofReal_im, ofReal_re, abs_zero]
      nlinarith
  obtain ⟨ρ, hρ, hbox⟩ := Metric.eventually_nhds_iff.1 hev
  have hmin : 0 < min ρ (min φ₀ (π - φ₀)) := lt_min hρ (lt_min hφI.1 (by linarith [hφI.2]))
  have hbox' : ∀ v φ : ℝ, |v| < min ρ (min φ₀ (π - φ₀)) →
      |φ - φ₀| < min ρ (min φ₀ (π - φ₀)) →
      |(vertexSpeed g a k v φ).im| < (vertexSpeed g a k v φ).re := fun v φ h1 h2 => by
    refine hbox (y := (v, φ)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
  exact ⟨min ρ (min φ₀ (π - φ₀)), hmin, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), hbox'⟩

/-- The points near a vertex at which the switches are studied. -/
structure InVertexBox (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (η : ℝ) (k : ℕ)
    (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (q : ℂ × ℂ) : Prop where
  eq_vertexMap : ∀ᶠ q' in 𝓝 q, f q' = vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k q'
  arg_near : |(edgeExp q.1).arg - Real.arccos (a (k + 1))| < ρ
  log_near : |Real.log ‖edgeExp q.1‖| < ρ
  abs_re : |q.1.re| < 1
  im_mul : q.1.im ≠ 0 → q.1.im * ((-1) ^ k * poly g a q.1).im < 0
  fst_near : |d.A k 0 * (vertexCoord k q).re| < η
  snd_near : |d.B k 1 * (vertexCoord k q).im| < η

theorem setOf_inVertexBox_mem_nhds (hr : IsRoots g a) (hη : 0 < η) (hk : k + 1 < 2 * g) {ρ : ℝ}
    (hρ : 0 < ρ) {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ᶠ q in 𝓝 (((a (k + 1) : ℝ) : ℂ), (0 : ℂ)),
      f q = vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k q) :
    {q | InVertexBox g a d η k f ρ q} ∈ 𝓝 (((a (k + 1) : ℝ) : ℂ), (0 : ℂ)) := by
  obtain ⟨hc1, hc2⟩ := abs_lt.1 (abs_root_lt_one hr hk)
  have hcos := cos_arccos_root hr hk
  set c := a (k + 1)
  set φ₀ := Real.arccos c
  have hφI : φ₀ ∈ Ioo 0 π := ⟨Real.arccos_pos.2 hc2, Real.arccos_lt_pi.2 hc1⟩
  have hsin : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi hφI.1 hφI.2
  have hedge : edgeExp (c : ℂ) = exp ((φ₀ : ℂ) * I) := by
    rw [← edgeExp_cos (by rw [← ofReal_sin, ofReal_re]; exact hsin), ← ofReal_cos, hcos]
  have harg : (edgeExp (c : ℂ)).arg = φ₀ := by
    rw [hedge, arg_exp, mul_I_im, ofReal_re]
    exact (toIocMod_eq_self _).2 ⟨by linarith [hφI.1, Real.pi_pos], by linarith [hφI.2]⟩
  have hnorm : Real.log ‖edgeExp (c : ℂ)‖ = 0 := by rw [hedge]; simp [norm_exp]
  have hec : ContinuousAt edgeExp (c : ℂ) :=
    (contDiffAt_edgeExp (Or.inl (by simp; nlinarith))).continuousAt
  have hslit : edgeExp (c : ℂ) ∈ slitPlane := Or.inr (by
    rw [hedge, exp_im]
    simp [hsin.ne'])
  have e1 : ∀ᶠ x in 𝓝 (c : ℂ), |(edgeExp x).arg - φ₀| < ρ :=
    (((continuousAt_arg hslit).comp hec).sub continuousAt_const).abs.eventually
      (eventually_lt_nhds (show |(edgeExp (c : ℂ)).arg - φ₀| < ρ by rwa [harg, sub_self, abs_zero]))
  have e2 : ∀ᶠ x in 𝓝 (c : ℂ), |Real.log ‖edgeExp x‖| < ρ :=
    ((hec.norm.log (norm_ne_zero_iff.2 (slitPlane_ne_zero hslit))).abs).eventually
      (eventually_lt_nhds (by simpa [hnorm] using hρ))
  have e3 : ∀ᶠ x in 𝓝 (c : ℂ), |x.re| < 1 :=
    (continuous_re.continuousAt.abs).eventually
      (eventually_lt_nhds (by simpa using abs_lt.2 ⟨hc1, hc2⟩))
  have hWc : Continuous (vertexCoord k) := by unfold vertexCoord; fun_prop
  have hW0 : vertexCoord k ((c : ℂ), (0 : ℂ)) = 0 := by simp [vertexCoord]
  have e4 : ∀ᶠ q : ℂ × ℂ in 𝓝 ((c : ℂ), (0 : ℂ)), |d.A k 0 * (vertexCoord k q).re| < η :=
    (((continuous_re.comp hWc).const_mul _).abs).continuousAt.eventually
      (eventually_lt_nhds (by simp [hW0, hη]))
  have e5 : ∀ᶠ q : ℂ × ℂ in 𝓝 ((c : ℂ), (0 : ℂ)), |d.B k 1 * (vertexCoord k q).im| < η :=
    (((continuous_im.comp hWc).const_mul _).abs).continuousAt.eventually
      (eventually_lt_nhds (by simp [hW0, hη]))
  filter_upwards [hf.eventually_nhds, continuousAt_fst.eventually e1,
    continuousAt_fst.eventually e2, continuousAt_fst.eventually e3,
    continuousAt_fst.eventually (eventually_im_mul_im_neg hr (k := k) (by omega)), e4, e5]
    with q h1 h2 h3 h4 h5 h6 h7 using ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- What is known of a point of a level curve near a vertex; `σ` is the side of the level and `φ`
its angle. -/
structure IsVertexStrand (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (k : ℕ)
    (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) (ρ u θ σ φ : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  abs_lt_rad : |σ * u| < ρ
  near : |φ - Real.arccos (a (k + 1))| < ρ
  fst_eq : (level g a u θ).1 = cosh ((σ * u : ℝ) + φ * I)
  side : 0 < σ * (level g a u θ).1.im
  product : σ * ((vertexCoord k (level g a u θ)).re * (vertexCoord k (level g a u θ)).im) < 0
  zero : f (level g a u θ) 0 = d.p k 0 + d.A k 0 * (vertexCoord k (level g a u θ)).re
  one : f (level g a u θ) 1 = d.p k 1 + d.B k 1 * (vertexCoord k (level g a u θ)).im
  two : f (level g a u θ) 2 =
    d.D k 2 * (vertexCoord k (level g a u θ) * vertexCoord k (level g a u θ)).re
  deriv_two : σ * deriv (fun t => f (level g a u t)) θ 2 < 0
  deriv_one : |(vertexCoord k (level g a u θ)).re| < |(vertexCoord k (level g a u θ)).im| →
    deriv (fun t => f (level g a u t)) θ 1 ≠ 0
  deriv_zero : |(vertexCoord k (level g a u θ)).im| < |(vertexCoord k (level g a u θ)).re| →
    deriv (fun t => f (level g a u t)) θ 0 ≠ 0

theorem sign_mul_sinh_pos {σ u s : ℝ} (hσ : σ = 1 ∨ σ = -1) (hu : 0 < u) (hs : 0 < s) :
    0 < σ * (Real.sinh (σ * u) * s) := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul]
    exact mul_pos (Real.sinh_pos_iff.2 hu) hs
  · rw [neg_one_mul, neg_one_mul, Real.sinh_neg, neg_mul, neg_neg]
    exact mul_pos (Real.sinh_pos_iff.2 hu) hs

theorem exists_isVertexStrand (hr : IsRoots g a) (hF : IsVertexFrame d k) {ρ : ℝ}
    (hρ : IsVertexRadius g a k ρ) {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {u : ℝ} (hu : 0 < u)
    {θ : ℝ} (hθ : InVertexBox g a d η k f ρ (level g a u θ)) :
    ∃ σ φ, IsVertexStrand g a d k f ρ u θ σ φ := by
  obtain ⟨hev, harg', hlog, hre, him, -, -⟩ := hθ
  obtain ⟨σ, β, hσ, hβ, hpol⟩ := exists_polar g a hu θ hre
  obtain ⟨hx, hargθ, hlogθ⟩ := hpol.self_of_nhds
  rw [sub_self, mul_zero, add_zero] at hx hargθ
  rw [hargθ] at harg'
  rw [hlogθ] at hlog
  set W := vertexCoord k (level g a u θ) with hW
  have hmem : ∀ t, vertexCoord k (level g a u t) * vertexCoord k (level g a u t) =
      (-1) ^ k * poly g a (level g a u t).1 := fun t =>
    vertexCoord_mul_self k (level_mem_curve hr hu t)
  have hsgn : 0 < σ * (level g a u θ).1.im := by
    rw [hx, im_cosh_add_mul_I]
    exact sign_mul_sinh_pos hσ hu (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
  have hts : σ * (W.re * W.im) < 0 := by
    have h1 := him fun h0 => by rw [h0, mul_zero] at hsgn; exact lt_irrefl _ hsgn
    rw [← hmem θ, mul_im] at h1
    rcases hσ with rfl | rfl <;> nlinarith
  -- derivatives
  set P : ℂ := (2 * σ : ℝ) * vertexSpeed g a k (σ * u) β with hP
  have hlin : HasDerivAt (fun t => β + 2 * σ * (t - θ)) (2 * σ) θ := by
    simpa using (((hasDerivAt_id θ).sub_const θ).const_mul (2 * σ)).const_add β
  have hFt : HasDerivAt (fun t => (-1) ^ k * poly g a (level g a u t).1) P θ := by
    have h1 := (hasDerivAt_poly_cosh g a k (σ * u) β).scomp_of_eq θ hlin (by simp)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hpol] with t ht
      simp only [Function.comp_apply, ht.1]
    · simp only [hP, real_smul]
  have hWd : DifferentiableAt ℝ (fun t => vertexCoord k (level g a u t)) θ :=
    (((contDiff_level hu).differentiable (by simp) θ).snd).mul_const _
  set V := deriv (fun t => vertexCoord k (level g a u t)) θ with hV'
  have hWV : 2 * W * V = P := by
    have h2 : HasDerivAt (fun t => (-1) ^ k * poly g a (level g a u t).1) (V * W + W * V) θ :=
      (hWd.hasDerivAt.mul hWd.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun t => (hmem t).symm)
    rw [hFt.unique h2]
    ring
  have hGb := hρ.speed (σ * u) β hlog harg'
  have hGp := lt_of_le_of_lt (abs_nonneg _) hGb
  have hPre : 0 < σ * P.re := by
    rw [hP, re_ofReal_mul]
    rcases hσ with rfl | rfl <;> linarith
  have hPim : |P.im| < |P.re| := by
    simp only [hP, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_pos hGp]
    refine mul_lt_mul_of_pos_left hGb ?_
    rcases hσ with rfl | rfl <;> norm_num
  have hfev : (fun t => f (level g a u t)) =ᶠ[𝓝 θ]
      fun t => vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k (level g a u t) :=
    ((contDiff_level hu).continuous.tendsto θ).eventually hev
  have hval : f (level g a u θ) = vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k (level g a u θ) :=
    hev.self_of_nhds
  have hre' := reCLM.hasFDerivAt.comp_hasDerivAt θ hWd.hasDerivAt
  have him' := imCLM.hasFDerivAt.comp_hasDerivAt θ hWd.hasDerivAt
  have hder := ((((hre'.smul_const (d.A k)).const_add (d.p k)).add
    (him'.smul_const (d.B k))).add (((hre'.pow 2).sub (him'.pow 2)).smul_const (d.D k)))
  have hderiv : deriv (fun t => f (level g a u t)) θ =
      V.re • d.A k + V.im • d.B k +
        ((2 : ℕ) * W.re ^ (2 - 1) * V.re - (2 : ℕ) * W.im ^ (2 - 1) * V.im) • d.D k :=
    hfev.deriv_eq.trans hder.deriv
  refine ⟨σ, β, hσ, hlog, harg', hx, hsgn, hts, ?_, ?_, ?_, ?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [hval]
    simp [vertexMap, hF.b_zero, hF.d_zero, mul_comm]
  · rw [hval]
    simp [vertexMap, hF.a_one, hF.d_one, mul_comm]
  · rw [hval]
    simp [vertexMap, hF.a_two, hF.b_two, hF.p_two, mul_comm, sq, mul_re]
  · rw [hderiv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hF.a_two, hF.b_two, mul_zero,
      zero_add, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    have h2 : σ * P.re = σ * (2 * W.re * V.re - 2 * W.im * V.im) := by
      rw [← hWV]
      simp
    nlinarith [hF.d_two]
  · rw [hderiv]
    simpa [hF.a_one, hF.d_one, hF.b_one] using im_ne_zero_of_two_mul_mul_eq hWV hPim h1
  · rw [hderiv]
    simpa [hF.b_zero, hF.d_zero, hF.a_zero] using re_ne_zero_of_two_mul_mul_eq hWV hPim h1

variable {ρ u θ σ φ : ℝ} {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}

theorem IsVertexStrand.re_ne_zero (hs : IsVertexStrand g a d k f ρ u θ σ φ) :
    (vertexCoord k (level g a u θ)).re ≠ 0 :=
  left_ne_zero_of_mul (right_ne_zero_of_mul hs.product.ne)

theorem IsVertexStrand.im_ne_zero (hs : IsVertexStrand g a d k f ρ u θ σ φ) :
    (vertexCoord k (level g a u θ)).im ≠ 0 :=
  right_ne_zero_of_mul (right_ne_zero_of_mul hs.product.ne)

/-- Near a vertex the column and the row are those of the quadrant. -/
theorem IsVertexStrand.isColumn_isRow (h : IsRectilinear g a δ d r) (hδ : IsWindow g a δ)
    (hk : k + 1 < 2 * g) (hF : IsVertexFrame d k) (hs : IsVertexStrand g a d k f ρ u θ σ φ)
    (hθ : InVertexBox g a d η k f ρ (level g a u θ)) :
    IsColumn g d r η (f (level g a u θ))
      (quadrantMark d η k (decide (d.p k 0 < f (level g a u θ) 0))
        (decide (d.p k 1 < f (level g a u θ) 1))).1 ∧
      IsRow g d r η (f (level g a u θ))
        (quadrantMark d η k (decide (d.p k 0 < f (level g a u θ) 0))
          (decide (d.p k 1 < f (level g a u θ) 1))).2 := by
  obtain ⟨qV, qH, hV, hH, -, -, -, -, hXV, hYH⟩ := h.exists_vertex_lines hδ hk
  have ne0 : f (level g a u θ) 0 ≠ d.p k 0 := by
    rw [hs.zero, Ne, add_eq_left]; exact mul_ne_zero hF.a_zero hs.re_ne_zero
  have ne1 : f (level g a u θ) 1 ≠ d.p k 1 := by
    rw [hs.one, Ne, add_eq_left]; exact mul_ne_zero hF.b_one hs.im_ne_zero
  constructor
  · refine ⟨k + 1, hk, qV, ?_, hXV ▸ ne0, fun _ => by simpa using ne1, ?_⟩
    · rw [hXV, hs.zero, add_sub_cancel_left]; exact hθ.fst_near
    · simp [quadrantMark, hXV, eq_true hV]
  · refine ⟨k, by omega, qH, ?_, hYH ▸ ne1, fun _ => ne0, ?_⟩
    · rw [hYH, hs.one, add_sub_cancel_left]; exact hθ.snd_near
    · simp [quadrantMark, hYH, eq_true hH]

/-- The kind of quadrant is the side of the level. -/
theorem IsVertexStrand.isQuadrantX_iff (hF : IsVertexFrame d k)
    (hs : IsVertexStrand g a d k f ρ u θ σ φ) :
    IsQuadrantX d k (decide (d.p k 0 < f (level g a u θ) 0))
      (decide (d.p k 1 < f (level g a u θ) 1)) ↔ σ = -1 := by
  rw [IsQuadrantX, decide_eq_decide, hs.zero, hs.one, lt_add_iff_pos_right, lt_add_iff_pos_right]
  have hts := hs.product
  set t := (vertexCoord k (level g a u θ)).re
  set s := (vertexCoord k (level g a u θ)).im
  have hpos : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → ((0 < x ↔ 0 < y) ↔ 0 < x * y) := fun {x y} hx hy => by
    rcases hx.lt_or_gt with hx' | hx' <;> rcases hy.lt_or_gt with hy' | hy' <;>
      simp [hx', hx'.not_gt, hy', hy'.not_gt, mul_pos_iff]
  rw [hpos (mul_ne_zero hF.a_zero hs.re_ne_zero) (mul_ne_zero hF.b_one hs.im_ne_zero),
    show d.A k 0 * t * (d.B k 1 * s) = d.A k 0 * d.B k 1 * (t * s) by ring]
  rcases (mul_ne_zero hF.a_zero hF.b_one).lt_or_gt with hAB | hAB <;>
    rcases hs.sign with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, neg_lt_zero] at hts <;>
    norm_num [hAB, hAB.not_gt, hts, hts.not_gt, mul_pos_iff]

/-- A mark at a vertex is taken at one point of a level curve. -/
theorem eq_of_isColumn_quadrantMark (hr : IsRoots g a) (h : IsRectilinear g a δ d r)
    (hδ : IsWindow g a δ) (hη : IsGap g r η) (hk : k + 1 < 2 * g) (hF : IsVertexFrame d k)
    (hρ : IsVertexRadius g a k ρ) (hu : 0 < u) {φ' : ℝ} {j : Bool × Bool}
    (hθ : InVertexBox g a d η k f ρ (level g a u θ))
    (hφ : InVertexBox g a d η k f ρ (level g a u φ'))
    (hzθ : f (level g a u θ) 2 = 0) (hzφ : f (level g a u φ') 2 = 0)
    (hcθ : IsColumn g d r η (f (level g a u θ)) (quadrantMark d η k j.1 j.2).1)
    (hcφ : IsColumn g d r η (f (level g a u φ')) (quadrantMark d η k j.1 j.2).1) :
    level g a u θ = level g a u φ' := by
  obtain ⟨σ, α, hs⟩ := exists_isVertexStrand hr hF hρ hu hθ
  obtain ⟨σ', α', hs'⟩ := exists_isVertexStrand hr hF hρ hu hφ
  have hq : ∀ {t σ α}, IsVertexStrand g a d k f ρ u t σ α →
      InVertexBox g a d η k f ρ (level g a u t) →
      IsColumn g d r η (f (level g a u t)) (quadrantMark d η k j.1 j.2).1 →
      decide (d.p k 0 < f (level g a u t) 0) = j.1 ∧
        decide (d.p k 1 < f (level g a u t) 1) = j.2 := by
    intro t σ α hs ht hct
    have e := (hs.isColumn_isRow h hδ hk hF ht).1.unique hη h hct
    simp only [quadrantMark, add_right_inj, mul_right_inj' hη.pos.ne'] at e
    exact eq_of_offsetX_eq e
  obtain ⟨s0, s1⟩ := hq hs hθ hcθ
  obtain ⟨s0', s1'⟩ := hq hs' hφ hcφ
  have hσσ : σ = σ' := by
    have h1 := hs.isQuadrantX_iff hF
    have h2 := hs'.isQuadrantX_iff hF
    rw [s0, s1] at h1
    rw [s0', s1'] at h2
    have h3 := h1.symm.trans h2
    rcases hs.sign with rfl | rfl <;> rcases hs'.sign with rfl | rfl <;>
      first | rfl | norm_num at h3
  subst hσσ
  have hre : ∀ {t α}, IsVertexStrand g a d k f ρ u t σ α → f (level g a u t) 2 = 0 →
      ((-1) ^ k * poly g a (cosh ((σ * u : ℝ) + (α : ℝ) * I))).re = 0 := fun {t α} hs hz => by
    rw [hs.two, mul_eq_zero] at hz
    rw [← hs.fst_eq, ← vertexCoord_mul_self k (level_mem_curve hr hu t)]
    exact hz.resolve_left hF.d_two.ne
  have hαα : α = α' := (hρ.strictMonoOn hs.abs_lt_rad).injOn
    (by simpa [Real.dist_eq] using hs.near) (by simpa [Real.dist_eq] using hs'.near)
    ((hre hs hzθ).trans (hre hs' hzφ).symm)
  have hx : (level g a u θ).1 = (level g a u φ').1 := by rw [hs.fst_eq, hs'.fst_eq, hαα]
  have hWW := (vertexCoord_mul_self k (level_mem_curve hr hu θ)).trans
    ((congrArg (fun x => (-1) ^ k * poly g a x) hx).trans
      (vertexCoord_mul_self k (level_mem_curve hr hu φ')).symm)
  have hW : vertexCoord k (level g a u θ) = vertexCoord k (level g a u φ') := by
    refine (mul_self_eq_mul_self_iff.1 hWW).resolve_right fun hneg => ?_
    have e : (d.p k 0 < f (level g a u θ) 0) ↔ d.p k 0 < f (level g a u φ') 0 :=
      decide_eq_decide.1 (s0.trans s0'.symm)
    rw [hs.zero, hs'.zero, hneg, neg_re, lt_add_iff_pos_right, lt_add_iff_pos_right, mul_neg,
      neg_pos] at e
    rcases (mul_ne_zero hF.a_zero hs'.re_ne_zero).lt_or_gt with hlt | hlt
    · exact hlt.not_gt (e.1 hlt)
    · exact hlt.not_gt (e.2 hlt)
  refine Prod.ext hx ?_
  have h1 := vertexCoord_mul_I_pow k (level g a u θ)
  rwa [hW, vertexCoord_mul_I_pow, eq_comm] at h1

/-- Every small level takes every mark at a vertex. -/
theorem eventually_exists_quadrantMark (hr : IsRoots g a) (h : IsRectilinear g a δ d r)
    (hδ : IsWindow g a δ) (hη : 0 < η) (hk : k + 1 < 2 * g) (hF : IsVertexFrame d k)
    (hρ : IsVertexRadius g a k ρ)
    (hf : ∀ᶠ q in 𝓝 (((a (k + 1) : ℝ) : ℂ), (0 : ℂ)),
      f q = vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k q) (j : Bool × Bool) :
    ∀ᶠ u in 𝓝[>] 0, ∃ θ, InVertexBox g a d η k f ρ (level g a u θ) ∧ f (level g a u θ) 2 = 0 ∧
      IsColumn g d r η (f (level g a u θ)) (quadrantMark d η k j.1 j.2).1 ∧
      IsRow g d r η (f (level g a u θ)) (quadrantMark d η k j.1 j.2).2 := by
  obtain ⟨σ, hσ, hσj⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (σ = -1 ↔ IsQuadrantX d k j.1 j.2) := by
    by_cases hj : IsQuadrantX d k j.1 j.2
    · exact ⟨-1, Or.inr rfl, iff_of_true rfl hj⟩
    · exact ⟨1, Or.inl rfl, iff_of_false (by norm_num) hj⟩
  have hcos := cos_arccos_root hr hk
  set φ₀ := Real.arccos (a (k + 1)) with hφ₀
  have hev := eventually_exists_level hr (β₀ := φ₀) (w₀ := 0)
    (by rw [hcos, zero_mul, poly_root_eq_zero (k := k) (by omega)])
    (V := {q | InVertexBox g a d η k f ρ q})
    (by rw [hcos]; exact setOf_inVertexBox_mem_nhds hr hη hk hρ.pos hf) hσ
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := eventually_prod_iff.1 hev
  obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.1 hpb
  set e := min ε ρ / 2 with he
  have he0 : 0 < e := half_pos (lt_min hε hρ.pos)
  have heρ : e < ρ := by linarith [min_le_right ε ρ, lt_min hε hρ.pos]
  have heε : e < ε := by linarith [min_le_left ε ρ, lt_min hε hρ.pos]
  have hin : φ₀ - e ∈ Metric.ball φ₀ ρ ∧ φ₀ + e ∈ Metric.ball φ₀ ρ := by
    simp [abs_of_pos he0, heρ]
  have hm := hρ.strictMonoOn (v := 0) (by simpa using hρ.pos)
  have hbase : ((-1) ^ k * poly g a (cosh (((0 : ℝ) : ℂ) + (φ₀ : ℂ) * I))).re = 0 := by
    rw [ofReal_zero, zero_add, cosh_mul_I, ← ofReal_cos, hcos,
      poly_root_eq_zero (k := k) (by omega), mul_zero, zero_re]
  have hlo : ((-1) ^ k * poly g a (cosh (((0 : ℝ) : ℂ) + ((φ₀ - e : ℝ) : ℂ) * I))).re < 0 :=
    lt_of_lt_of_eq (hm hin.1 (Metric.mem_ball_self hρ.pos) (by linarith)) hbase
  have hhi : 0 < ((-1) ^ k * poly g a (cosh (((0 : ℝ) : ℂ) + ((φ₀ + e : ℝ) : ℂ) * I))).re :=
    lt_of_eq_of_lt hbase.symm (hm (Metric.mem_ball_self hρ.pos) hin.2 (by linarith))
  have hFc : ∀ x : ℝ, Continuous fun u : ℝ =>
      ((-1) ^ k * poly g a (cosh ((σ * u : ℝ) + (x : ℂ) * I))).re := fun x =>
    continuous_re.comp (continuous_const.mul ((contDiff_poly g a).continuous.comp
      (Complex.continuous_cosh.comp (by fun_prop))))
  filter_upwards [hpa, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((hFc (φ₀ - e)).continuousAt.eventually (eventually_lt_nhds
      (show ((-1) ^ k * poly g a (cosh ((σ * 0 : ℝ) + ((φ₀ - e : ℝ) : ℂ) * I))).re < 0 by
        rw [mul_zero]; exact hlo))),
    nhdsWithin_le_nhds ((hFc (φ₀ + e)).continuousAt.eventually (eventually_gt_nhds
      (show 0 < ((-1) ^ k * poly g a (cosh ((σ * 0 : ℝ) + ((φ₀ + e : ℝ) : ℂ) * I))).re by
        rw [mul_zero]; exact hhi)))] with u hpau (hu : 0 < u) hl' hr'
  obtain ⟨φ, hφ, hφ0⟩ := intermediate_value_Icc (show φ₀ - e ≤ φ₀ + e by linarith)
    (fun x _ => (continuous_re.continuousAt.comp
      (hasDerivAt_poly_cosh g a k (σ * u) x).continuousAt).continuousWithinAt)
    ⟨hl'.le, hr'.le⟩
  have hφe : |φ - φ₀| ≤ e := abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  obtain ⟨hx, -, hboth⟩ := hprod hpau (hεb (show φ ∈ Metric.ball φ₀ ε by
    rw [Metric.mem_ball, Real.dist_eq]; linarith))
  obtain ⟨hU₁, hU₂⟩ := hboth rfl
  set t₁ := σ * φ / 2
  have hsin : 0 < Real.sin φ := hρ.sin_pos (lt_of_le_of_lt hφe heρ)
  -- the data at a point over the zero
  have hzero : ∀ t, InVertexBox g a d η k f ρ (level g a u t) →
      (level g a u t).1 = cosh ((σ * u : ℝ) + φ * I) →
      f (level g a u t) 2 = 0 ∧ ∃ α, IsVertexStrand g a d k f ρ u t σ α := by
    intro t ht hxt
    obtain ⟨σ', α, hs⟩ := exists_isVertexStrand hr hF hρ hu ht
    have hσσ : σ = σ' := by
      have h1 : 0 < σ * (level g a u t).1.im := by
        rw [hxt, im_cosh_add_mul_I]
        exact sign_mul_sinh_pos hσ hu hsin
      have h2 := hs.side
      rcases hσ with rfl | rfl <;> rcases hs.sign with rfl | rfl <;> first | rfl | linarith
    refine ⟨?_, α, hσσ ▸ hs⟩
    rw [hs.two, vertexCoord_mul_self k (level_mem_curve hr hu t), hxt,
      show ((-1) ^ k * poly g a (cosh ((σ * u : ℝ) + φ * I))).re = 0 from hφ0, mul_zero]
  have hfst : (level g a u (t₁ + π)).1 = (level g a u t₁).1 := by rw [level_add_pi]
  obtain ⟨hz₁, α₁, hs₁⟩ := hzero t₁ hU₁ hx
  obtain ⟨hz₂, α₂, hs₂⟩ := hzero (t₁ + π) hU₂ (hfst.trans hx)
  have hneg : vertexCoord k (level g a u (t₁ + π)) = -vertexCoord k (level g a u t₁) := by
    rw [level_add_pi, vertexCoord, vertexCoord, neg_mul]
  -- the two sheets are on the two sides
  obtain ⟨t, ht, hz, α, hs, htj⟩ : ∃ t, InVertexBox g a d η k f ρ (level g a u t) ∧
      f (level g a u t) 2 = 0 ∧ ∃ α, IsVertexStrand g a d k f ρ u t σ α ∧
      decide (d.p k 0 < f (level g a u t) 0) = j.1 := by
    by_cases h1 : decide (d.p k 0 < f (level g a u t₁) 0) = j.1
    · exact ⟨t₁, hU₁, hz₁, α₁, hs₁, h1⟩
    · refine ⟨t₁ + π, hU₂, hz₂, α₂, hs₂, ?_⟩
      have hne := mul_ne_zero hF.a_zero hs₁.re_ne_zero
      rw [hs₁.zero] at h1
      rw [hs₂.zero, hneg, neg_re, mul_neg]
      simp only [lt_add_iff_pos_right, neg_pos] at h1 ⊢
      rcases hne.lt_or_gt with hlt | hlt <;> cases hj : j.1 <;>
        simp [hlt, hlt.not_gt, hj] at h1 ⊢
  have hj2 : decide (d.p k 1 < f (level g a u t) 1) = j.2 := by
    have h2 := (hs.isQuadrantX_iff hF).trans hσj
    rw [htj, IsQuadrantX, IsQuadrantX] at h2
    by_cases hp : 0 < d.A k 0 * d.B k 1 <;>
      cases h1 : j.1 <;> cases h3 : j.2 <;>
      cases h4 : decide (d.p k 1 < f (level g a u t) 1) <;> simp [hp, h1, h3, h4] at h2 ⊢
  obtain ⟨hcol, hrow⟩ := hs.isColumn_isRow h hδ hk hF ht
  rw [htj, hj2] at hcol hrow
  exact ⟨t, ht, hz, hcol, hrow⟩

/-- **The small level curves switch once in every quadrant at a vertex.** -/
theorem exists_isLocallySwitched_vertex (hr : IsRoots g a) (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) (hl : IsLevelled g a d r) (hη : IsGap g r η)
    (hk : k + 1 < 2 * g) (hf : ∀ᶠ q in 𝓝 (((a (k + 1) : ℝ) : ℂ), (0 : ℂ)),
      f q = vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k q) :
    ∃ U ∈ 𝓝 (((a (k + 1) : ℝ) : ℂ), (0 : ℂ)),
      IsLocallySwitched g a d r η f U (fun s : Bool × Bool => quadrantMark d η k s.1 s.2)
        (fun s => IsQuadrantX d k s.1 s.2) := by
  have hF := h.isVertexFrame hr hl hδ.1.le hk
  obtain ⟨ρ, hρ⟩ := exists_isVertexRadius hr hk
  refine ⟨{q | InVertexBox g a d η k f ρ q}, setOf_inVertexBox_mem_nhds hr hη.pos hk hρ.pos hf,
    { column := fun u hu θ hU _ => ?_
      row := fun u hu θ hU _ => ?_
      deriv_one := fun u hu θ hU hz => ?_
      deriv_zero := fun u hu θ hU hz => ?_
      switch := fun u hu θ hU _ => ?_
      unique := fun u hu θ φ j hθ hφ hzθ hzφ hcθ _ hcφ _ =>
        eq_of_isColumn_quadrantMark hr h hδ hη hk hF hρ hu hθ hφ hzθ hzφ hcθ hcφ
      exists_switch := eventually_exists_quadrantMark hr h hδ hη.pos hk hF hρ hf }⟩
  all_goals obtain ⟨σ, α, hs⟩ := exists_isVertexStrand hr hF hρ hu hU
  · exact ⟨_, (hs.isColumn_isRow h hδ hk hF hU).1⟩
  · exact ⟨_, (hs.isColumn_isRow h hδ hk hF hU).2⟩
  · refine hs.deriv_one (lt_of_not_ge fun hle => ?_)
    rw [hs.two, mul_re] at hz
    nlinarith [mul_self_le_mul_self (abs_nonneg _) hle, hF.d_two,
      abs_mul_abs_self (vertexCoord k (level g a u θ)).re,
      abs_mul_abs_self (vertexCoord k (level g a u θ)).im]
  · refine hs.deriv_zero (re_mul_self_pos_iff.1 ?_)
    rw [hs.two] at hz
    nlinarith [hF.d_two]
  · refine ⟨(decide (d.p k 0 < f (level g a u θ) 0), decide (d.p k 1 < f (level g a u θ) 1)),
      (hs.isColumn_isRow h hδ hk hF hU).1, (hs.isColumn_isRow h hδ hk hF hU).2, ?_⟩
    have h2 := hs.deriv_two
    have hq := hs.isQuadrantX_iff hF
    rcases hs.sign with rfl | rfl
    · exact Or.inr ⟨by linarith, fun hx => by linarith [hq.1 hx]⟩
    · exact Or.inl ⟨by linarith, hq.2 rfl⟩

end Knot.SpineModel

end
