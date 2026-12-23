/-
A three-component link in the 3-sphere with a ball that it meets in four radial strands.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Manifold.SphereChart
import Canon.Lemmas.Manifold.SphereCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A model link for Conway mutation

`Knot.MutationModel.link η σ τ` has three components in the 3-sphere.  The first two are great
circles with a bump each, the third is a small round circle.  In the coordinates
`Knot.MutationModel.chart` the first two cross the unit sphere along the diagonals of the
horizontal plane and pass each other inside the ball; the circle floats inside the ball above
them.  The bump of the first component is inside the ball and is placed by `η`, the bump of the
second one is away from the coordinates and is present when `τ` holds, and `σ` directs the circle.
Turning the ball about the vertical axis exchanges `link η σ τ` with `link (!η) (!σ) τ`.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot.MutationModel

/-- The sign of a Boolean. -/
def sgn (b : Bool) : ℝ := bif b then -1 else 1

/-- A smooth bump on the unit circle, supported where `9/10 < c` and `0 < s`. -/
def bump (c s : ℝ) : ℝ := smoothTransition (10 * c - 9) * smoothTransition s

/-- An odd smooth function that vanishes near `0` and is `1` from `1/2` on. -/
def shift (v : ℝ) : ℝ := smoothTransition (4 * v - 1) - smoothTransition (-(4 * v) - 1)

/-- The size of the bump of each component. -/
def coef (η τ : Bool) (i : Fin 3) (t : ℝ) : ℝ :=
  ![bump (cos t) (sgn η * sin t), bif τ then bump (-cos t) (sin t) else 0, 0] i

/-- The three curves before they are scaled to the unit sphere. -/
def vec (σ : Bool) (i : Fin 3) (β t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ![!₂[cos t, sin t, sin t, cos t * ((1 + β) / 4)],
    !₂[cos t, sin t, -sin t, cos t * ((β / 2 - 1) / 4)],
    !₂[1, cos t / 10, sgn σ * sin t / 10, 7 / 10]] i

/-- A vector scaled to length one. -/
def unitVec (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := ‖v‖⁻¹ • v

/-- The curves of the link. -/
def curve (η σ τ : Bool) (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  unitVec (vec σ i (coef η τ i t) t)

/-- The bump is nonnegative. -/
theorem bump_nonneg (c s : ℝ) : 0 ≤ bump c s :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

/-- The bump is at most `1`. -/
theorem bump_le_one (c s : ℝ) : bump c s ≤ 1 :=
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)

/-- The bump vanishes for `c ≤ 9/10`. -/
theorem bump_eq_zero {c : ℝ} (h : c ≤ 9 / 10) (s : ℝ) : bump c s = 0 := by
  rw [bump, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The size of each bump lies between `0` and `1`. -/
theorem coef_mem (η τ : Bool) (i : Fin 3) (t : ℝ) :
    coef η τ i t ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp [coef, bump_nonneg, bump_le_one]
  cases τ <;> simp [bump_nonneg, bump_le_one]

/-- The size of each bump depends smoothly on the parameter. -/
theorem contDiff_coef (η τ : Bool) (i : Fin 3) : ContDiff ℝ ∞ (coef η τ i) := by
  have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have h : ∀ (a b : ℝ), ContDiff ℝ ∞ fun t => bump (a * cos t) (b * sin t) := fun a b =>
    (hS.comp (((contDiff_const.mul (contDiff_const.mul contDiff_cos)).sub contDiff_const))).mul
      (hS.comp (contDiff_const.mul contDiff_sin))
  fin_cases i
  · unfold coef; simpa using h 1 (sgn η)
  · unfold coef
    cases τ
    · simpa using (contDiff_const (c := (0 : ℝ)))
    · simpa using h (-1) 1
  · unfold coef; simpa using (contDiff_const (c := (0 : ℝ)))

/-- The unscaled curves avoid the origin. -/
theorem vec_ne_zero (σ : Bool) (i : Fin 3) (β t : ℝ) : vec σ i β t ≠ 0 := by
  intro h
  have h0 : vec σ i β t 0 = 0 := by rw [h]; rfl
  have h1 : vec σ i β t 1 = 0 := by rw [h]; rfl
  have := sin_sq_add_cos_sq t
  fin_cases i <;> simp [vec] at h0 h1
  all_goals rw [h0, h1] at this; norm_num at this

/-- Scaling a nonzero vector with `unitVec` gives a vector of length one. -/
theorem norm_unitVec {v : EuclideanSpace ℝ (Fin 4)} (h : v ≠ 0) : ‖unitVec v‖ = 1 := by
  rw [unitVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The curves with their bump as a separate variable form smooth maps of two variables. -/
theorem contDiff_unitVec_vec (σ : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => unitVec (vec σ i p.1 p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => vec σ i p.1 p.2 := by
    refine contDiff_piLp' 2 fun k => ?_
    fin_cases i <;> fin_cases k <;> simp [vec] <;> fun_prop
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℝ => ‖vec σ i p.1 p.2‖ :=
    h.norm ℝ fun p => vec_ne_zero σ i _ _
  have hi : ContDiff ℝ ∞ fun p : ℝ × ℝ => ‖vec σ i p.1 p.2‖⁻¹ :=
    hn.inv fun p => norm_ne_zero_iff.2 (vec_ne_zero σ i _ _)
  exact hi.smul h

/-- Each curve of the link is smooth. -/
theorem contDiff_curve (η σ τ : Bool) (i : Fin 3) : ContDiff ℝ ∞ (curve η σ τ i) := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => (coef η τ i t, t) := (contDiff_coef η τ i).prodMk contDiff_id
  exact ContDiff.comp (g := fun p : ℝ × ℝ => unitVec (vec σ i p.1 p.2))
    (f := fun t : ℝ => (coef η τ i t, t)) (contDiff_unitVec_vec σ i) hc

/-- Each curve of the link has period `2π`. -/
theorem periodic_curve (η σ τ : Bool) (i : Fin 3) :
    Function.Periodic (curve η σ τ i) (2 * π) := fun t => by
  simp [curve, vec, coef]

/-- Each curve of the link has nowhere vanishing velocity. -/
theorem deriv_curve_ne_zero (η σ τ : Bool) (i : Fin 3) (t : ℝ) :
    deriv (curve η σ τ i) t ≠ 0 := by
  intro h0
  have hc : HasDerivAt (curve η σ τ i) 0 t := by
    have := ((contDiff_curve η σ τ i).differentiable (by simp) t).hasDerivAt
    rwa [h0] at this
  set V := fun u => vec σ i (coef η τ i u) u with hV
  have hne : ∀ u, ‖V u‖ ≠ 0 := fun u => norm_ne_zero_iff.2 (vec_ne_zero σ i _ _)
  have heq : V = fun u => ‖V u‖ • curve η σ τ i u := by
    funext u
    simp only [curve, unitVec, smul_smul, hV]
    rw [mul_inv_cancel₀ (hne u), one_smul]
  have hVd : Differentiable ℝ V := by
    have h : ContDiff ℝ ∞ V := by
      have := contDiff_coef η τ i
      refine contDiff_piLp' 2 fun k => ?_
      fin_cases i <;> fin_cases k <;> simp [hV, vec] <;> fun_prop
    exact h.differentiable (by simp)
  have hN : DifferentiableAt ℝ (fun u => ‖V u‖) t :=
    (hVd t).norm ℝ (norm_ne_zero_iff.1 (hne t))
  set a := deriv (fun u => ‖V u‖) t
  have hV' : HasDerivAt V (a • curve η σ τ i t) t := by
    have := hN.hasDerivAt.smul hc
    rw [smul_zero, zero_add] at this
    exact heq ▸ this
  have hk : ∀ k : Fin 4, HasDerivAt (fun u => V u k) (a * curve η σ τ i t k) t := fun k => by
    simpa [Function.comp_def] using (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t hV'
  have h1 : curve η σ τ i t = ‖V t‖⁻¹ • V t := rfl
  set b := a * ‖V t‖⁻¹
  have hb : ∀ k : Fin 4, a * curve η σ τ i t k = b * V t k := fun k => by
    rw [h1]; simp [b]; ring
  have := sin_sq_add_cos_sq t
  have hc0 := hk 0
  have hc1 := hk 1
  have hc2 := hk 2
  rw [hb] at hc0 hc1 hc2
  fin_cases i <;> simp [hV, vec] at hc0 hc1 hc2
  · have e0 := hc0.unique (hasDerivAt_cos t)
    have e1 := hc1.unique (hasDerivAt_sin t)
    have : (1 : ℝ) = 0 := by linear_combination -this + sin t * e0 - cos t * e1
    norm_num at this
  · have e0 := hc0.unique (hasDerivAt_cos t)
    have e1 := hc1.unique (hasDerivAt_sin t)
    have : (1 : ℝ) = 0 := by linear_combination -this + sin t * e0 - cos t * e1
    norm_num at this
  · have e0 : b = 0 := hc0.unique (hasDerivAt_const t (1 : ℝ))
    have e1 := hc1.unique ((hasDerivAt_cos t).div_const 10)
    have e2 := hc2.unique (((hasDerivAt_sin t).const_mul (sgn σ)).div_const 10)
    rw [e0] at e1 e2
    cases σ <;> simp [sgn] at e1 e2 <;> nlinarith

/-- The sign of a Boolean is nonzero. -/
theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

/-- Negating a Boolean flips its sign. -/
theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- Proportional vectors of the curves belong to the same point of the parametrization. -/
theorem vec_proportional {σ σ' : Bool} {i j : Fin 3} {β β' s t k : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hβ' : β' ∈ Set.Icc (0 : ℝ) 1) (hk : 0 < k)
    (h : vec σ i β s = k • vec σ' j β' t) :
    i = j ∧ k = 1 ∧ cos s = cos t ∧
      (if i = 2 then sgn σ * sin s = sgn σ' * sin t else
        sin s = sin t ∧ (cos s ≠ 0 → β = β')) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  obtain ⟨b0, b1⟩ := hβ
  obtain ⟨c0, c1⟩ := hβ'
  fin_cases i <;> fin_cases j <;> simp [vec] at h0 h1 h2 h3 ⊢
  · have hk2 : k ^ 2 = 1 := by
      linear_combination -(k ^ 2) * ht + hs - (cos s + k * cos t) * h0 - (sin s + k * sin t) * h1
    have : k = 1 := by nlinarith
    subst this
    simp only [one_mul] at h0 h1 h3
    exact ⟨rfl, h0, h1, fun hc => by
      rw [← h0] at h3; exact by linarith [mul_left_cancel₀ hc h3]⟩
  · have hsin : sin s = 0 := by linarith
    have : cos s ≠ 0 := by intro hc; rw [hc, hsin] at hs; norm_num at hs
    have e : cos s * ((1 + β) / 4) = cos s * ((β' / 2 - 1) / 4) := by rw [h3, h0]; ring
    linarith [mul_left_cancel₀ this e]
  · have e : cos s * ((1 + β) / 4) = k * (7 / 10) := h3
    nlinarith [mul_le_mul_of_nonneg_left (show (1 + β) / 4 ≤ 1 / 2 by linarith) hk.le]
  · have hsin : sin s = 0 := by linarith
    have : cos s ≠ 0 := by intro hc; rw [hc, hsin] at hs; norm_num at hs
    have e : cos s * ((β / 2 - 1) / 4) = cos s * ((1 + β') / 4) := by rw [h3, h0]; ring
    linarith [mul_left_cancel₀ this e]
  · have hk2 : k ^ 2 = 1 := by
      linear_combination -(k ^ 2) * ht + hs - (cos s + k * cos t) * h0 - (sin s + k * sin t) * h1
    have : k = 1 := by nlinarith
    subst this
    simp only [one_mul] at h0 h1 h3
    exact ⟨rfl, h0, h1, fun hc => by
      rw [← h0] at h3; exact by linarith [mul_left_cancel₀ hc h3]⟩
  · nlinarith [mul_le_mul_of_nonneg_left (show (β / 2 - 1) / 4 ≤ 0 by linarith) hk.le]
  · have e0 : k * cos t = 1 := h0.symm
    nlinarith
  · have e0 : k * cos t = 1 := h0.symm
    nlinarith
  · have : k = 1 := h0.symm
    subst this
    simp only [one_mul] at h1 h2
    exact ⟨rfl, by linarith, by linarith⟩

/-- Equal unit vectors of the curves belong to proportional vectors. -/
theorem exists_smul_of_unitVec_eq {v w : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : unitVec v = unitVec w) : ∃ k : ℝ, 0 < k ∧ v = k • w := by
  refine ⟨‖v‖ * ‖w‖⁻¹, mul_pos (norm_pos_iff.2 hv) (inv_pos.2 (norm_pos_iff.2 hw)), ?_⟩
  calc v = ‖v‖ • unitVec v := by
        rw [unitVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
    _ = ‖v‖ • unitVec w := by rw [h]
    _ = (‖v‖ * ‖w‖⁻¹) • w := by rw [unitVec, smul_smul]

/-- Equal points of two of the curves. -/
theorem curve_eq {η η' σ σ' τ τ' : Bool} {i j : Fin 3} {s t : ℝ}
    (h : curve η σ τ i s = curve η' σ' τ' j t) :
    i = j ∧ cos s = cos t ∧
      (if i = 2 then sgn σ * sin s = sgn σ' * sin t else
        sin s = sin t ∧ (cos s ≠ 0 → coef η τ i s = coef η' τ' j t)) := by
  obtain ⟨k, hk, hv⟩ := exists_smul_of_unitVec_eq (vec_ne_zero σ i _ _) (vec_ne_zero σ' j _ _) h
  obtain ⟨a, -, b, c⟩ := vec_proportional (coef_mem η τ i s) (coef_mem η' τ' j t) hk hv
  exact ⟨a, b, c⟩

/-- A point of the circle determines the angle up to a whole number of turns. -/
theorem exists_int_of_cos_sin {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by linarith⟩

/-- Two parameters give the same point only on the same curve, up to whole turns. -/
theorem injective_curve (η σ τ : Bool) (i j : Fin 3) (s t : ℝ)
    (h : curve η σ τ i s = curve η σ τ j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨rfl, hc, hs⟩ := curve_eq h
  refine ⟨rfl, exists_int_of_cos_sin hc ?_⟩
  split_ifs at hs with h2
  · exact mul_left_cancel₀ (sgn_ne_zero σ) hs
  · exact hs.1

/-- The model link. -/
def link (η σ τ : Bool) : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  Link.ofSphereCurve (curve η σ τ) (contDiff_curve η σ τ)
    (fun i t => mem_sphere_zero_iff_norm.2 (norm_unitVec (vec_ne_zero σ i _ _)))
    (periodic_curve η σ τ) (deriv_curve_ne_zero η σ τ) (injective_curve η σ τ)

/-- The link is given by its curves in `ℝ⁴`. -/
theorem coe_link (η σ τ : Bool) (i : Fin 3) (t : ℝ) :
    (link η σ τ i t : EuclideanSpace ℝ (Fin 4)) = curve η σ τ i t := rfl

/-- The map that lowers the two skew strands into one plane near and outside the sphere. -/
def straighten (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, x 2 + shift (2 * x 0 * x 1) / 4]

/-- The inverse of `straighten`. -/
def unstraighten (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, x 1, x 2 - shift (2 * x 0 * x 1) / 4]

/-- The coordinates around the ball: `straighten`, then the inverse central projection. -/
def chart (x : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨Manifold.gnomonicInvFun (straighten x),
    mem_sphere_zero_iff_norm.2 (Manifold.norm_gnomonicInvFun _)⟩

/-- The inverse of `chart`, on the half space `0 < y 0`. -/
def coords (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  unstraighten (Manifold.gnomonicFun y)

/-- The shift function is smooth. -/
theorem contDiff_shift : ContDiff ℝ ∞ shift := by
  have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact (hS.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (hS.comp ((contDiff_const.mul contDiff_id).neg.sub contDiff_const))

/-- The straightening map is smooth. -/
theorem contDiff_straighten : ContDiff ℝ ∞ straighten := by
  have := contDiff_shift
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [straighten] <;> fun_prop

/-- The inverse of the straightening map is smooth. -/
theorem contDiff_unstraighten : ContDiff ℝ ∞ unstraighten := by
  have := contDiff_shift
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [unstraighten] <;> fun_prop

/-- `unstraighten` undoes `straighten`. -/
theorem unstraighten_straighten (x : EuclideanSpace ℝ (Fin 3)) :
    unstraighten (straighten x) = x := by
  ext k; fin_cases k <;> simp [straighten, unstraighten]

/-- `straighten` undoes `unstraighten`. -/
theorem straighten_unstraighten (x : EuclideanSpace ℝ (Fin 3)) :
    straighten (unstraighten x) = x := by
  ext k; fin_cases k <;> simp [straighten, unstraighten]

/-- The coordinates of a chart point are the original point. -/
theorem coords_chart (x : EuclideanSpace ℝ (Fin 3)) : coords (chart x).1 = x := by
  simp [coords, chart, Manifold.gnomonicFun_gnomonicInvFun, unstraighten_straighten]

/-- Chart points have positive first coordinate. -/
theorem chart_apply_zero_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < (chart x).1 0 := by
  show 0 < Manifold.gnomonicInvFun (straighten x) 0
  rw [Manifold.gnomonicInvFun_apply_zero]
  exact inv_pos.2 (Manifold.sqrt_one_add_norm_sq_pos _)

/-- On the half space of positive first coordinate the chart undoes the coordinates. -/
theorem chart_coords {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : 0 < y.1 0) :
    chart (coords y.1) = y :=
  Subtype.ext (by
    simp only [chart, coords, straighten_unstraighten]
    exact Manifold.gnomonicInvFun_gnomonicFun (by simp) h)

/-- The chart is injective. -/
theorem injective_chart : Function.Injective chart := fun x y h => by
  rw [← coords_chart x, h, coords_chart]

/-- The chart, read in `ℝ⁴`, is smooth. -/
theorem contDiff_coe_chart : ContDiff ℝ ∞ fun x => (chart x).1 :=
  (Manifold.contDiff_gnomonicInvFun.of_le le_top).comp contDiff_straighten

/-- The chart is a smooth map into the sphere. -/
theorem contMDiff_chart : ContMDiff (𝓡 3) (𝓡 3) ∞ chart := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 contDiff_coe_chart)
    (fun x => (chart x).2)

/-- The coordinates are differentiable where the first coordinate is nonzero. -/
theorem differentiableAt_coords {y : EuclideanSpace ℝ (Fin 4)} (h : y 0 ≠ 0) :
    DifferentiableAt ℝ coords y := by
  refine (contDiff_unstraighten.differentiable (by simp) _).comp y ?_
  have : IsOpen {z : EuclideanSpace ℝ (Fin 4) | z 0 ≠ 0} :=
    isOpen_ne_fun (EuclideanSpace.proj (0 : Fin 4)).continuous continuous_const
  exact (Manifold.contDiffOn_gnomonicFun.differentiableOn (by simp)).differentiableAt
    (this.mem_nhds h)

/-- The derivative of the chart, read in `ℝ⁴`, is injective. -/
theorem fderiv_coe_chart_injective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ (fun z => (chart z).1) x) := by
  have hg : DifferentiableAt ℝ (fun z => (chart z).1) x :=
    contDiff_coe_chart.differentiable (by simp) x
  have hF : DifferentiableAt ℝ coords (chart x).1 :=
    differentiableAt_coords (chart_apply_zero_pos x).ne'
  have h : (fderiv ℝ coords (chart x).1).comp (fderiv ℝ (fun z => (chart z).1) x) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x hF hg, show coords ∘ (fun z => (chart z).1) = id from funext coords_chart]
    exact fderiv_id
  intro v w hvw
  simpa using (DFunLike.congr_fun h v).symm.trans
    ((congrArg (fderiv ℝ coords (chart x).1) hvw).trans (DFunLike.congr_fun h w))

/-- The central projection ignores nonzero scalar factors. -/
theorem gnomonicFun_smul {k : ℝ} (hk : k ≠ 0) (v : EuclideanSpace ℝ (Fin 4)) :
    Manifold.gnomonicFun (k • v) = Manifold.gnomonicFun v := by
  ext j
  fin_cases j <;> simp [Manifold.gnomonicFun] <;> field_simp

/-- Scaling to length one keeps the sign of the first coordinate. -/
theorem unitVec_apply_zero_pos_iff {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    0 < unitVec v 0 ↔ 0 < v 0 := by
  simp [unitVec, mul_pos_iff_of_pos_left, hv]

/-- A curve point has positive first coordinate exactly on the circle or where `cos t > 0`. -/
theorem curve_apply_zero_pos_iff {η σ τ : Bool} {i : Fin 3} {t : ℝ} :
    0 < curve η σ τ i t 0 ↔ i = 2 ∨ 0 < cos t := by
  rw [curve, unitVec_apply_zero_pos_iff (vec_ne_zero σ i _ _)]
  fin_cases i <;> simp [vec]

/-- The coordinates of a curve point are computed from its unscaled vector. -/
theorem coords_curve (η σ τ : Bool) (i : Fin 3) (t : ℝ) :
    coords (curve η σ τ i t) =
      unstraighten (Manifold.gnomonicFun (vec σ i (coef η τ i t) t)) := by
  rw [coords, curve, unitVec,
    gnomonicFun_smul (inv_ne_zero (norm_ne_zero_iff.2 (vec_ne_zero σ i _ _)))]

/-- The shift is `1` from `1/2` on. -/
theorem shift_of_half_le {v : ℝ} (h : 1 / 2 ≤ v) : shift v = 1 := by
  rw [shift, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The shift vanishes on `[-1/4, 1/4]`. -/
theorem shift_of_abs_le {v : ℝ} (h : |v| ≤ 1 / 4) : shift v = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [shift, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The shift is an odd function. -/
theorem shift_neg (v : ℝ) : shift (-v) = -shift v := by
  simp only [shift]
  ring_nf

/-- For nonnegative arguments the shift lies between `0` and `1`. -/
theorem shift_mem {v : ℝ} (h : 0 ≤ v) : shift v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [shift, smoothTransition.zero_of_nonpos (x := -(4 * v) - 1) (by linarith), sub_zero]
  exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The height over the diagonal of a strand in the coordinates. -/
def height (i : Fin 3) (β u : ℝ) : ℝ :=
  ![(1 + β - shift (2 * u * u)) / 4, (β / 2 - 1 + shift (2 * u * u)) / 4, 0] i

/-- The first two components in coordinates. -/
theorem coords_curve_strand (η σ τ : Bool) {i : Fin 3} (hi : i ≠ 2) {t : ℝ} (hc : cos t ≠ 0) :
    coords (curve η σ τ i t) =
      !₂[tan t, (if i = 0 then 1 else -1) * tan t, height i (coef η τ i t) (tan t)] := by
  rw [coords_curve, tan_eq_sin_div_cos]
  ext k
  fin_cases i
  · fin_cases k <;> simp [vec, unstraighten, Manifold.gnomonicFun, height, hc] <;> ring_nf
  · fin_cases k <;> simp [vec, unstraighten, Manifold.gnomonicFun, height, hc]
    · ring
    · ring
    · rw [shift_neg, div_eq_inv_mul (sin t)]
      ring
  · exact absurd rfl hi

/-- The third component in coordinates. -/
theorem coords_curve_circle (η σ τ : Bool) (t : ℝ) :
    coords (curve η σ τ 2 t) = !₂[cos t / 10, sgn σ * sin t / 10, 7 / 10] := by
  rw [coords_curve]
  have h : |2 * (cos t / 10) * (sgn σ * sin t / 10)| ≤ 1 / 4 := by
    have := sin_sq_add_cos_sq t
    rw [abs_le]
    cases σ <;> simp only [sgn, cond_true, cond_false] <;> constructor <;>
      nlinarith [sq_nonneg (cos t - sin t), sq_nonneg (cos t + sin t)]
  ext k
  fin_cases k <;> simp [vec, unstraighten, Manifold.gnomonicFun]
  exact shift_of_abs_le h

/-- If `cos t > 9/10` then `tan² t < 1/4`. -/
theorem tan_sq_of_lt_cos {t : ℝ} (h : 9 / 10 < cos t) : tan t * tan t < 1 / 4 := by
  have hc : 0 < cos t := by linarith
  have := sin_sq_add_cos_sq t
  rw [tan_eq_sin_div_cos, div_mul_div_comm, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The bump of the first component vanishes where `cos t ≤ 9/10`. -/
theorem coef_eq_zero_of_cos_le {η τ : Bool} {t : ℝ} (h : cos t ≤ 9 / 10) :
    coef η τ 0 t = 0 := by
  simp [coef, bump_eq_zero h]

/-- The bump of the second component vanishes where `cos t > 0`. -/
theorem coef_one_eq_zero {η τ : Bool} {t : ℝ} (h : 0 < cos t) : coef η τ 1 t = 0 := by
  cases τ <;> simp [coef, bump_eq_zero (c := -cos t) (by linarith)]

/-- Where `cos t > 0` and `tan² t ≥ 1/4` the strand has height zero. -/
theorem height_eq_zero {η τ : Bool} {i : Fin 3} {t : ℝ} (hc : 0 < cos t)
    (h : 1 / 4 ≤ tan t * tan t) : height i (coef η τ i t) (tan t) = 0 := by
  have h0 : cos t ≤ 9 / 10 := not_lt.1 fun h' => not_lt.2 h (tan_sq_of_lt_cos h')
  have hs : shift (2 * tan t * tan t) = 1 := shift_of_half_le (by linarith)
  fin_cases i <;> simp [height, hs, coef_eq_zero_of_cos_le h0, coef_one_eq_zero hc]

/-- The height of a strand has absolute value at most `1/2`. -/
theorem height_sq_le {β u : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    height i β u ^ 2 ≤ 1 / 4 := by
  obtain ⟨b0, b1⟩ := hβ
  have := shift_mem (v := 2 * u * u) (by nlinarith [mul_self_nonneg u])
  obtain ⟨s0, s1⟩ := this
  fin_cases i <;> simp [height] <;> nlinarith

/-- The squared length of the coordinates of the first two components. -/
theorem norm_sq_coords_strand (η σ τ : Bool) {i : Fin 3} (hi : i ≠ 2) {t : ℝ} (hc : cos t ≠ 0) :
    ‖coords (curve η σ τ i t)‖ ^ 2 =
      2 * (tan t * tan t) + height i (coef η τ i t) (tan t) ^ 2 := by
  rw [coords_curve_strand η σ τ hi hc, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  split_ifs <;> simp <;> ring

/-- The third component stays deep inside the ball. -/
theorem norm_sq_coords_circle (η σ τ : Bool) (t : ℝ) :
    ‖coords (curve η σ τ 2 t)‖ ^ 2 = 1 / 2 := by
  rw [coords_curve_circle, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have := sin_sq_add_cos_sq t
  cases σ <;> simp [sgn] <;> nlinarith

/-- A point lies on the image of the link exactly when it is the point of some parameter. -/
theorem chart_mem_carrier_iff {η σ τ : Bool} {x : EuclideanSpace ℝ (Fin 3)} :
    chart x ∈ (link η σ τ).carrier ↔
      ∃ i t, 0 < curve η σ τ i t 0 ∧ coords (curve η σ τ i t) = x := by
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨i, t, h⟩
    refine ⟨i, t, ?_, ?_⟩
    · rw [← coe_link η σ τ i t, h]; exact chart_apply_zero_pos x
    · rw [← coe_link η σ τ i t, h, coords_chart]
  · rintro ⟨i, t, h, rfl⟩
    exact ⟨i, t, (chart_coords (y := link η σ τ i t) h).symm⟩

/-- A real with square `1/2` has absolute value `1/√2`. -/
theorem abs_eq_inv_sqrt_two {a : ℝ} (h : a ^ 2 = 1 / 2) : |a| = (sqrt 2)⁻¹ := by
  rw [← sqrt_sq_eq_abs, h, one_div, sqrt_inv]

/-- In the coordinates the link crosses the collar `|‖x‖ - 1| < 1/10` along four radial
segments. -/
theorem radial (η σ τ : Bool) {x : EuclideanSpace ℝ (Fin 3)} (hx : |‖x‖ - 1| < 1 / 10) :
    chart x ∈ (link η σ τ).carrier ↔
      ∃ p : EuclideanSpace ℝ (Fin 3),
        (|p 0| = (sqrt 2)⁻¹ ∧ |p 1| = (sqrt 2)⁻¹ ∧ p 2 = 0) ∧ x = ‖x‖ • p := by
  obtain ⟨hlo, -⟩ := abs_lt.1 hx
  have hr : 9 / 10 < ‖x‖ := by linarith
  rw [chart_mem_carrier_iff]
  constructor
  · rintro ⟨i, t, hpos, rfl⟩
    have hsq : 81 / 100 < ‖coords (curve η σ τ i t)‖ ^ 2 := by nlinarith
    have hi : i ≠ 2 := by rintro rfl; rw [norm_sq_coords_circle] at hsq; norm_num at hsq
    have hc : 0 < cos t := (curve_apply_zero_pos_iff.1 hpos).resolve_left hi
    have hn := norm_sq_coords_strand η σ τ hi hc.ne'
    have hh := height_sq_le (u := tan t) (coef_mem η τ i t) i
    have hu : 1 / 4 ≤ tan t * tan t := by nlinarith
    rw [height_eq_zero hc hu] at hn
    set r := ‖coords (curve η σ τ i t)‖
    have hr0 : r ≠ 0 := by linarith
    refine ⟨r⁻¹ • coords (curve η σ τ i t), ?_, by rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]⟩
    have ha : (r⁻¹ * tan t) ^ 2 = 1 / 2 := by
      field_simp
      nlinarith
    rw [coords_curve_strand η σ τ hi hc.ne', height_eq_zero hc hu]
    refine ⟨by simpa [abs_mul] using abs_eq_inv_sqrt_two ha, ?_, by simp⟩
    split_ifs <;> simpa [abs_mul] using abs_eq_inv_sqrt_two ha
  · rintro ⟨p, ⟨h0, h1, h2⟩, hxp⟩
    have hq : ∀ a : ℝ, |a| = (sqrt 2)⁻¹ → a ^ 2 = 1 / 2 := fun a ha => by
      rw [← sq_abs, ha, inv_pow, sq_sqrt (by norm_num)]; norm_num
    set u := ‖x‖ * p 0 with hu
    have hu2 : 1 / 4 ≤ tan (arctan u) * tan (arctan u) := by
      rw [tan_arctan, hu, mul_mul_mul_comm, show p 0 * p 0 = 1 / 2 by linarith [hq _ h0, pow_two (p 0)]]
      nlinarith
    have hc := cos_arctan_pos u
    have key : ∀ i : Fin 3, i ≠ 2 → (if i = 0 then 1 else -1) * p 0 = p 1 →
        0 < curve η σ τ i (arctan u) 0 ∧ coords (curve η σ τ i (arctan u)) = x := by
      intro i hi hp
      refine ⟨curve_apply_zero_pos_iff.2 (Or.inr hc), ?_⟩
      rw [coords_curve_strand η σ τ hi hc.ne', height_eq_zero hc hu2, tan_arctan]
      conv_rhs => rw [hxp]
      ext k
      fin_cases k <;> simp [hu, ← hp, h2]
    rcases abs_eq_abs.1 (h0.trans h1.symm) with h | h
    · exact ⟨0, _, key 0 (by decide) (by simpa using h)⟩
    · exact ⟨1, _, key 1 (by decide) (by simp [h])⟩

/-- A point of the link outside the ball is on the first two components, and the bump of the
first one vanishes there. -/
theorem outside {η σ τ : Bool} {i : Fin 3} {t : ℝ}
    (h : link η σ τ i t ∉ chart '' ball 0 1) : i ≠ 2 ∧ (i = 0 → cos t ≤ 9 / 10) := by
  have key : 0 < curve η σ τ i t 0 → 1 ≤ ‖coords (curve η σ τ i t)‖ ^ 2 := by
    intro hpos
    by_contra hlt
    refine h ⟨_, mem_ball_zero_iff.2 ?_, chart_coords (y := link η σ τ i t) hpos⟩
    rw [coe_link]
    nlinarith [norm_nonneg (coords (curve η σ τ i t))]
  constructor
  · rintro rfl
    have := key (curve_apply_zero_pos_iff.2 (Or.inl rfl))
    rw [norm_sq_coords_circle] at this
    norm_num at this
  · rintro rfl
    by_contra hlt
    rw [not_le] at hlt
    have hc : 0 < cos t := by linarith
    have := key (curve_apply_zero_pos_iff.2 (Or.inr hc))
    rw [norm_sq_coords_strand η σ τ (by decide) hc.ne'] at this
    nlinarith [tan_sq_of_lt_cos hlt, height_sq_le (u := tan t) (coef_mem η τ 0 t) 0]

/-- The derivative of a bump vanishes where the bump does. -/
theorem deriv_coef_eq_zero {η τ : Bool} {i : Fin 3} {t : ℝ} (h : coef η τ i t = 0) :
    deriv (coef η τ i) t = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun u => h ▸ (coef_mem η τ i u).1)

/-- Where the two bumps vanish the curves have the same velocity. -/
theorem deriv_curve_eq {η η' σ σ' τ τ' : Bool} {i : Fin 3} (hi : i ≠ 2) {t : ℝ}
    (h : coef η τ i t = coef η' τ' i t)
    (hd : deriv (coef η τ i) t = deriv (coef η' τ' i) t) :
    deriv (curve η σ τ i) t = deriv (curve η' σ' τ' i) t := by
  have hσ : (fun p : ℝ × ℝ => unitVec (vec σ i p.1 p.2)) =
      fun p : ℝ × ℝ => unitVec (vec σ' i p.1 p.2) := by
    have hv : ∀ β u, vec σ i β u = vec σ' i β u := fun β u => by
      fin_cases i <;> simp [vec] at hi ⊢
    funext p
    rw [hv]
  have hG : DifferentiableAt ℝ (fun p : ℝ × ℝ => unitVec (vec σ i p.1 p.2)) (coef η τ i t, t) :=
    (contDiff_unitVec_vec σ i).differentiable (by simp) _
  have c1 : HasDerivAt (fun u => (coef η τ i u, u)) (deriv (coef η τ i) t, (1 : ℝ)) t :=
    ((contDiff_coef η τ i).differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_id t)
  have c2 : HasDerivAt (fun u => (coef η' τ' i u, u)) (deriv (coef η' τ' i) t, (1 : ℝ)) t :=
    ((contDiff_coef η' τ' i).differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_id t)
  have h1 := hG.hasFDerivAt.comp_hasDerivAt (f := fun u => (coef η τ i u, u)) t c1
  have hG' : HasFDerivAt (fun p : ℝ × ℝ => unitVec (vec σ' i p.1 p.2))
      (fderiv ℝ (fun p : ℝ × ℝ => unitVec (vec σ i p.1 p.2)) (coef η τ i t, t))
      (coef η' τ' i t, t) := by
    rw [← hσ, ← h]
    exact hG.hasFDerivAt
  have h2 := hG'.comp_hasDerivAt (f := fun u => (coef η' τ' i u, u)) t c2
  unfold curve
  simp only [Function.comp_def] at h1 h2
  rw [h1.deriv, h2.deriv, hd]

/-- The half turn about the vertical axis. -/
def turn (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-x 0, -x 1, x 2]

/-- The shift of the parameter under the half turn. -/
def turnShift : Fin 3 → ℝ := ![0, 0, π]

/-- The half turn takes the curves of `link η σ τ` in the coordinates to those of
`link (!η) (!σ) τ'`, run backwards. -/
theorem turn_coords_curve (η σ τ τ' : Bool) (i : Fin 3) {t : ℝ} (h : 0 < curve η σ τ i t 0) :
    0 < curve (!η) (!σ) τ' i (turnShift i - t) 0 ∧
      turn (coords (curve η σ τ i t)) = coords (curve (!η) (!σ) τ' i (turnShift i - t)) := by
  rcases eq_or_ne i 2 with rfl | hi
  · refine ⟨curve_apply_zero_pos_iff.2 (Or.inl rfl), ?_⟩
    rw [coords_curve_circle, coords_curve_circle]
    ext k
    fin_cases k <;> simp [turn, turnShift, sgn_not, cos_pi_sub, sin_pi_sub] <;> ring
  · have hc := (curve_apply_zero_pos_iff.1 h).resolve_left hi
    have hk : turnShift i = 0 := by
      fin_cases i <;> simp [turnShift] at hi ⊢
    rw [hk, zero_sub]
    have hc' : 0 < cos (-t) := by rwa [cos_neg]
    refine ⟨curve_apply_zero_pos_iff.2 (Or.inr hc'), ?_⟩
    rw [coords_curve_strand η σ τ hi hc.ne', coords_curve_strand _ _ τ' hi hc'.ne']
    have hcoef : coef (!η) τ' i (-t) = coef η τ i t := by
      fin_cases i
      · simp [coef, sgn_not]
      · simp [coef_one_eq_zero hc, coef_one_eq_zero hc']
      · exact absurd rfl hi
    have hh : ∀ β u, height i β (-u) = height i β u := fun β u => by
      simp [height]
    ext k
    fin_cases k <;> simp [turn, hcoef, hh]

/-- Near a parameter with positive first coordinate the half turned curve is the other one. -/
theorem eventually_turn (η σ τ τ' : Bool) (i : Fin 3) {t : ℝ} (h : 0 < curve η σ τ i t 0) :
    ∀ᶠ u in nhds t, (chart (turn (coords (curve η σ τ i u)))).1 =
      curve (!η) (!σ) τ' i (turnShift i - u) := by
  have ho : ∀ᶠ u in nhds t, 0 < curve η σ τ i u 0 :=
    ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp
      (contDiff_curve η σ τ i).continuous).continuousAt.eventually (eventually_gt_nhds h)
  filter_upwards [ho] with u hu
  obtain ⟨h1, h2⟩ := turn_coords_curve η σ τ τ' i hu
  rw [h2]
  exact congrArg Subtype.val (chart_coords (y := link (!η) (!σ) τ' i (turnShift i - u)) h1)

/-- The half turn about the vertical axis is linear. -/
def turnCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := turn
      map_add' := fun x y => by ext k; fin_cases k <;> simp [turn] <;> ring
      map_smul' := fun c x => by ext k; fin_cases k <;> simp [turn] }

/-- The velocities on the two sides of the half turn: if `w` is the velocity in the coordinates
of a point of `link η σ τ`, the turned point moves on `link (!η) (!σ) τ` with velocity `-turn w`. -/
theorem deriv_turn (η σ τ τ' : Bool) (i : Fin 3) {t : ℝ} (h : 0 < curve η σ τ i t 0)
    {w : EuclideanSpace ℝ (Fin 3)}
    (hw : fderiv ℝ (fun z => (chart z).1) (coords (curve η σ τ i t)) w =
      deriv (curve η σ τ i) t) :
    fderiv ℝ (fun z => (chart z).1) (turn (coords (curve η σ τ i t))) (turn w) =
      -deriv (curve (!η) (!σ) τ' i) (turnShift i - t) := by
  have hP : Differentiable ℝ fun z => (chart z).1 := contDiff_coe_chart.differentiable (by simp)
  have hc := ((differentiableAt_coords h.ne').hasFDerivAt.comp_hasDerivAt t
    ((contDiff_curve η σ τ i).differentiable (by simp) t).hasDerivAt)
  have hev : (fun u => (chart (coords (curve η σ τ i u))).1) =ᶠ[nhds t] curve η σ τ i := by
    have ho : ∀ᶠ u in nhds t, 0 < curve η σ τ i u 0 :=
      ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp
        (contDiff_curve η σ τ i).continuous).continuousAt.eventually (eventually_gt_nhds h)
    filter_upwards [ho] with u hu
    exact congrArg Subtype.val (chart_coords (y := link η σ τ i u) hu)
  have h1 := ((hP _).hasFDerivAt.comp_hasDerivAt t hc).deriv
  simp only [Function.comp_def] at h1
  rw [Filter.EventuallyEq.deriv_eq hev] at h1
  rw [fderiv_coe_chart_injective _ (hw.trans h1)]
  have h2 := ((hP _).hasFDerivAt.comp_hasDerivAt t (turnCLM.hasFDerivAt.comp_hasDerivAt t hc)).deriv
  have hr : HasDerivAt (fun u => curve (!η) (!σ) τ' i (turnShift i - u))
      (-deriv (curve (!η) (!σ) τ' i) (turnShift i - t)) t :=
    ((contDiff_curve (!η) (!σ) τ' i).differentiable (by simp) _).hasDerivAt.comp_const_sub _ t
  simp only [Function.comp_def] at h2
  replace h2 : deriv (fun u => (chart (turn (coords (curve η σ τ i u)))).1) t =
      fderiv ℝ (fun z => (chart z).1) (turn (coords (curve η σ τ i t)))
        (turn (fderiv ℝ coords (curve η σ τ i t) (deriv (curve η σ τ i) t))) := h2
  rw [Filter.EventuallyEq.deriv_eq
    (f₁ := fun u => (chart (turn (coords (curve η σ τ i u)))).1) (eventually_turn η σ τ τ' i h),
    hr.deriv] at h2
  exact h2.symm

/-- A point of the first component with a positive bump. -/
theorem coef_pos : 0 < coef false false 0 (1 / 10) := by
  have h1 : (9 : ℝ) / 10 < cos (1 / 10) :=
    lt_of_lt_of_le (by norm_num) (one_sub_sq_div_two_le_cos (x := (1 / 10 : ℝ)))
  have h2 : 0 < sin (1 / 10 : ℝ) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  simpa [coef, sgn, bump] using
    mul_pos (smoothTransition.pos_of_pos (show 0 < 10 * cos (1 / 10 : ℝ) - 9 by linarith))
      (smoothTransition.pos_of_pos h2)

/-- For `0 ≤ a ≤ 1/10` one has `cos a > 9/10`. -/
theorem cos_lt_of_pos {a : ℝ} (h : 0 ≤ a) (h' : a ≤ 1 / 10) : 9 / 10 < cos a :=
  lt_of_lt_of_le (by nlinarith) (one_sub_sq_div_two_le_cos (x := a))

/-- The inclusion of the sphere after the differential of the chart. -/
theorem coe_mfderiv_chart (x w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Subtype.val : sphere (0 : EuclideanSpace ℝ
      (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (chart x) (mfderiv (𝓡 3) (𝓡 3) chart x w) =
      fderiv ℝ (fun z => (chart z).1) x w := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hval : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (chart x) := (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun
    (mfderiv_comp x hval (contMDiff_chart.mdifferentiableAt (by simp))) w).symm

/-- The differential of the chart is injective. -/
theorem mfderiv_chart_injective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) chart x) := fun v w h =>
  fderiv_coe_chart_injective x
    ((coe_mfderiv_chart x v).symm.trans ((congrArg _ h).trans (coe_mfderiv_chart x w)))

/-- The velocity of a component, as a tangent vector of the sphere. -/
def vel (η σ τ : Bool) (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (link η σ τ i) t (1 : ℝ)

/-- The inclusion of the sphere takes the velocity to the derivative of the curve. -/
theorem coe_vel (η σ τ : Bool) (i : Fin 3) (t : ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Subtype.val : sphere (0 : EuclideanSpace ℝ
      (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (link η σ τ i t) (vel η σ τ i t) =
      deriv (curve η σ τ i) t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [← fderiv_apply_one_eq_deriv]
  exact (DFunLike.congr_fun (Manifold.mfderiv_coe_sphere_comp
    (((link η σ τ).contMDiff i).mdifferentiableAt (by simp))) (1 : ℝ)).symm

/-- The velocity of each component never vanishes. -/
theorem vel_ne_zero (η σ τ : Bool) (i : Fin 3) (t : ℝ) : vel η σ τ i t ≠ 0 := fun h => by
  refine deriv_curve_ne_zero η σ τ i t ((coe_vel η σ τ i t).symm.trans ?_)
  rw [h]
  exact map_zero _

/-- A velocity is known from the derivative of the curve in `ℝ⁴`. -/
theorem vel_eq_vel {η η' σ σ' τ τ' : Bool} {i j : Fin 3} {s t : ℝ}
    (h : link η' σ' τ' j s = link η σ τ i t)
    (hd : deriv (curve η' σ' τ' j) s = deriv (curve η σ τ i) t) :
    vel η' σ' τ' j s = vel η σ τ i t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine Manifold.injective_mfderiv_coe_sphere (link η' σ' τ' j s) ?_
  refine (coe_vel η' σ' τ' j s).trans (hd.trans ?_)
  rw [h]
  exact (coe_vel η σ τ i t).symm

/-- The velocity of a curve has period `2π`. -/
theorem periodic_deriv_curve (η σ τ : Bool) (i : Fin 3) {s t : ℝ} {k : ℤ}
    (h : s - t = k * (2 * π)) : deriv (curve η σ τ i) s = deriv (curve η σ τ i) t := by
  obtain rfl : s = t + k * (2 * π) := by linarith
  rw [← deriv_comp_add_const, funext ((periodic_curve η σ τ i).int_mul k)]

/-- The coordinates of a point of the link that lies in the image of the chart. -/
theorem coords_of_eq {η σ τ : Bool} {i : Fin 3} {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : link η σ τ i t = chart x) :
    0 < curve η σ τ i t 0 ∧ coords (curve η σ τ i t) = x := by
  rw [← coe_link η σ τ i t, h]
  exact ⟨chart_apply_zero_pos x, coords_chart x⟩

/-- Outside the ball the two links have the same points. -/
theorem carrier_outside {η σ : Bool} {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : q ∉ chart '' ball 0 1) :
    q ∈ (link (!η) (!σ) false).carrier ↔ q ∈ (link η σ false).carrier := by
  have key : ∀ η σ : Bool, q ∈ (link η σ false).carrier →
      q ∈ (link (!η) (!σ) false).carrier := by
    intro η σ h
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range] at h ⊢
    obtain ⟨i, t, rfl⟩ := h
    obtain ⟨hi, hc⟩ := outside hq
    refine ⟨i, t, Subtype.ext ?_⟩
    simp only [coe_link, curve]
    fin_cases i
    · simp [vec, coef_eq_zero_of_cos_le (hc rfl)]
    · simp [vec, coef]
    · exact absurd rfl hi
  exact ⟨fun h => by simpa using key _ _ h, key η σ⟩

/-- In the coordinates the second link is the turned first one. -/
theorem carrier_inside (η σ τ τ' : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    chart (turn x) ∈ (link (!η) (!σ) τ').carrier ↔ chart x ∈ (link η σ τ).carrier := by
  have key : ∀ (η σ τ τ' : Bool) (x : EuclideanSpace ℝ (Fin 3)),
      chart x ∈ (link η σ τ).carrier → chart (turn x) ∈ (link (!η) (!σ) τ').carrier := by
    intro η σ τ τ' x h
    rw [chart_mem_carrier_iff] at h ⊢
    obtain ⟨i, t, hpos, rfl⟩ := h
    obtain ⟨h1, h2⟩ := turn_coords_curve η σ τ τ' i hpos
    exact ⟨i, _, h1, h2.symm⟩
  refine ⟨fun h => ?_, key η σ τ τ' x⟩
  have ht : turn (turn x) = x := by ext k; fin_cases k <;> simp [turn]
  simpa [ht] using key _ _ τ' τ _ h

/-- Common points of the two links outside the ball have the same velocity. -/
theorem vel_outside {η σ τ' : Bool} {i j : Fin 3} {s t : ℝ}
    (h : link (!η) (!σ) τ' j s = link η σ false i t)
    (hout : link η σ false i t ∉ chart '' ball 0 1) :
    vel (!η) (!σ) τ' j s = vel η σ false i t := by
  refine vel_eq_vel h ?_
  obtain ⟨rfl, hc, hs⟩ := curve_eq (congrArg Subtype.val h)
  obtain ⟨hi, h0⟩ := outside hout
  rw [if_neg hi] at hs
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin hc hs.1
  rw [periodic_deriv_curve _ _ _ _ hk]
  have hz : coef η false j t = 0 := by
    fin_cases j
    · exact coef_eq_zero_of_cos_le (h0 rfl)
    · simp [coef]
    · exact absurd rfl hi
  have hz' : coef (!η) τ' j t = 0 := by
    by_cases hct : cos t = 0
    · fin_cases j
      · exact coef_eq_zero_of_cos_le (h0 rfl)
      · cases τ' <;> simp [coef, hct]
        exact bump_eq_zero (by norm_num) _
      · exact absurd rfl hi
    · have e : coef (!η) τ' j s = coef (!η) τ' j t := by
        fin_cases j <;> simp [coef, hc, hs.1]
      rw [← e, hs.2 (hc ▸ hct), hz]
  exact deriv_curve_eq hi (hz'.trans hz.symm)
    ((deriv_coef_eq_zero hz').trans (deriv_coef_eq_zero hz).symm)

/-- The turned points move backwards. -/
theorem vel_inside {η σ τ τ' : Bool} {i j : Fin 3} {s t : ℝ} {x w : EuclideanSpace ℝ (Fin 3)}
    (hi : link η σ τ i t = chart x) (hj : link (!η) (!σ) τ' j s = chart (turn x))
    (hw : mfderiv (𝓡 3) (𝓡 3) chart x w = vel η σ τ i t) :
    vel (!η) (!σ) τ' j s = (-1 : ℝ) • mfderiv (𝓡 3) (𝓡 3) chart (turn x) (turn w) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨hpos, hx⟩ := coords_of_eq hi
  have hw4 : fderiv ℝ (fun z => (chart z).1) x w = deriv (curve η σ τ i) t := by
    rw [← coe_mfderiv_chart, hw, ← hi]
    exact coe_vel η σ τ i t
  obtain ⟨h1, h2⟩ := turn_coords_curve η σ τ τ' i hpos
  have he : link (!η) (!σ) τ' j s = link (!η) (!σ) τ' i (turnShift i - t) := by
    rw [hj, ← hx, h2, ← coe_link (!η) (!σ) τ' i (turnShift i - t)]
    exact chart_coords (y := link (!η) (!σ) τ' i (turnShift i - t)) h1
  obtain ⟨rfl, k, hk⟩ := (link (!η) (!σ) τ').injective he
  subst hx
  have hd := deriv_turn η σ τ τ' j hpos hw4
  rw [← periodic_deriv_curve _ _ _ _ hk] at hd
  refine Manifold.injective_mfderiv_coe_sphere (link (!η) (!σ) τ' j s) ?_
  refine (coe_vel (!η) (!σ) τ' j s).trans ?_
  rw [hj]
  refine Eq.trans ?_ (ContinuousLinearMap.map_smul _ _ _).symm
  rw [show deriv (curve (!η) (!σ) τ' j) s = (-1 : ℝ) • fderiv ℝ (fun z => (chart z).1)
    (turn (coords (curve η σ τ j t))) (turn w) by rw [hd, neg_one_smul, neg_neg]]
  exact congrArg _ (coe_mfderiv_chart _ _).symm

/-- A point of `link false false false` in the ball whose turned point is off the link. -/
theorem exists_turn_not_mem : ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    chart x ∈ (link false false false).carrier ∧
      chart (turn x) ∉ (link false false false).carrier := by
  have hc : 0 < cos (1 / 10 : ℝ) := by linarith [cos_lt_of_pos (a := 1 / 10) (by norm_num) le_rfl]
  have hp : 0 < curve false false false 0 (1 / 10) 0 := curve_apply_zero_pos_iff.2 (Or.inr hc)
  refine ⟨coords (curve false false false 0 (1 / 10)), ?_,
    chart_mem_carrier_iff.2 ⟨0, _, hp, rfl⟩, fun h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    have := norm_sq_coords_strand false false false (i := 0) (by decide) hc.ne'
    nlinarith [tan_sq_of_lt_cos (cos_lt_of_pos (a := 1 / 10) (by norm_num) le_rfl),
      height_sq_le (u := tan (1 / 10)) (coef_mem false false 0 (1 / 10)) 0]
  obtain ⟨h1, h2⟩ := turn_coords_curve false false false false 0 hp
  rw [h2, chart_mem_carrier_iff] at h
  obtain ⟨j, u, hu, he⟩ := h
  have : link false false false j u = link true true false 0 (turnShift 0 - 1 / 10) := by
    rw [← chart_coords (y := link false false false j u) hu,
      ← chart_coords (y := link true true false 0 (turnShift 0 - 1 / 10)) h1]
    simp only [coe_link, he, Bool.not_false]
  obtain ⟨rfl, hcu, hsu⟩ := curve_eq (congrArg Subtype.val this)
  simp only [turnShift, Matrix.cons_val_zero, zero_sub, cos_neg, sin_neg] at hcu hsu
  have e := hsu.2 (by rw [hcu]; exact hc.ne')
  have hsn : (0 : ℝ) ≤ sin (1 / 10) :=
    (sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])).le
  have := coef_pos
  simp [coef, sgn, hcu, hsu.1] at e this
  simp only [one_div] at hsn
  simp only [bump, smoothTransition.zero_of_nonpos (show -sin (10 : ℝ)⁻¹ ≤ 0 by linarith),
    mul_zero] at e this
  linarith

/-- A point of `link true true true` off the chart that is off `link false false false`. -/
theorem exists_outside_mem : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    q ∉ chart '' ball 0 1 ∧ q ∈ (link true true true).carrier ∧
      q ∉ (link false false false).carrier := by
  have hc := cos_lt_of_pos (a := 1 / 10) (by norm_num) le_rfl
  have hcs : cos (π - 1 / 10) < -(9 / 10) := by rw [cos_pi_sub]; linarith
  refine ⟨link true true true 1 (π - 1 / 10), ?_, Set.mem_iUnion.2 ⟨1, _, rfl⟩, fun h => ?_⟩
  · rintro ⟨x, -, hx⟩
    have := curve_apply_zero_pos_iff.1 (coords_of_eq hx.symm).1
    rcases this with h | h
    · exact absurd h (by decide)
    · linarith
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range] at h
  obtain ⟨j, u, hu⟩ := h
  obtain ⟨rfl, hcu, hsu⟩ := curve_eq (congrArg Subtype.val hu)
  have e := hsu.2 (by rw [hcu]; linarith)
  have hp : 0 < bump (-cos (π - 1 / 10)) (sin (π - 1 / 10)) :=
    mul_pos (smoothTransition.pos_of_pos (by linarith)) (smoothTransition.pos_of_pos
      (by rw [sin_pi_sub]; exact sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])))
  simp [coef] at e hp
  linarith

/-- A point of the first component off the chart. -/
theorem not_mem_chart_image (η σ τ : Bool) :
    link η σ τ 0 (π / 2) ∉ chart '' ball 0 1 := by
  rintro ⟨x, -, hx⟩
  rcases curve_apply_zero_pos_iff.1 (coords_of_eq hx.symm).1 with h | h
  · exact absurd h (by decide)
  · simp at h

end Knot.MutationModel
