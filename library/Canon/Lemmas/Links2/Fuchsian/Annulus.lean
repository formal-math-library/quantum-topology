import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# The annulus as a quotient of the upper half-plane

The multiplications by the powers of `4` are a cyclic group of hyperbolic isometries of the upper
half-plane, and the quotient is an open annulus.

## Main definitions and results

* `Published2.Links.scaling`: the matrix of the multiplication by `4 ^ n`.
* `Published2.Links.annulusProj`: the covering of the annulus.
* `Published2.Links.annulusCurve`: the closed curve round the annulus under the imaginary axis.
-/

open scoped UpperHalfPlane MatrixGroups Topology
open Set

noncomputable section

namespace Published2.Links

/-- The matrices with the diagonal entries `2 ^ n` and `2 ^ (-n)`. -/
def scaling : Multiplicative ℤ →* SL(2, ℝ) where
  toFun n := ⟨!![2 ^ n.toAdd, 0; 0, 2 ^ (-n.toAdd)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← zpow_add₀ two_ne_zero, add_neg_cancel,
      zpow_zero]⟩
  map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
  map_mul' m n := Subtype.ext (by
    change _ = !![2 ^ m.toAdd, 0; 0, 2 ^ (-m.toAdd)] * !![2 ^ n.toAdd, 0; 0, 2 ^ (-n.toAdd)]
    simp [zpow_add₀, mul_comm])

/-- The matrix `scaling n` multiplies the points of the upper half-plane by `4 ^ n`. -/
theorem coe_scaling_smul (n : Multiplicative ℤ) (z : ℍ) :
    ((scaling n • z : ℍ) : ℂ) = 4 ^ n.toAdd * z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have h : (4 : ℂ) ^ n.toAdd = 2 ^ n.toAdd * 2 ^ n.toAdd := by
    rw [← mul_zpow]
    norm_num
  change (((2 ^ n.toAdd : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) /
    (((0 : ℝ) : ℂ) * z + ((2 ^ (-n.toAdd) : ℝ) : ℂ)) = _
  rw [h]
  push_cast
  rw [zpow_neg]
  field_simp
  ring

/-- The matrices of the non-trivial scalings are hyperbolic. -/
theorem isHyperbolic_scaling (n : Multiplicative ℤ) (hn : n ≠ 1) :
    (scaling n : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
  have h0 : (2 : ℝ) ^ n.toAdd * 2 ^ (-n.toAdd) = 1 := by
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  have h1 : (2 : ℝ) ^ n.toAdd ≠ 2 ^ (-n.toAdd) := fun h => hn (Multiplicative.toAdd.injective (by
    have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h
    rw [toAdd_one]
    omega))
  change 0 < (!![2 ^ n.toAdd, 0; 0, 2 ^ (-n.toAdd)] : Matrix (Fin 2) (Fin 2) ℝ).discr
  rw [Matrix.discr_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  have := sq_pos_of_ne_zero (sub_ne_zero.2 h1)
  nlinarith

/-- Different scalings have different matrices. -/
theorem scaling_injective : Function.Injective scaling :=
  (injective_iff_map_eq_one scaling).2 fun n hn => by
    by_contra hne
    have h := isHyperbolic_scaling n hne
    rw [hn, Matrix.IsHyperbolic, Matrix.discr_fin_two] at h
    norm_num [Matrix.trace_fin_two] at h

/-- The annulus: the quotient of the upper half-plane by the multiplication by `4`. -/
abbrev Annulus : Type := Quotient (MulAction.orbitRel scaling.range ℍ)

/-- The covering of the annulus by the upper half-plane. -/
def annulusProj : ℍ → Annulus := Quotient.mk _

/-- Two points have the same image in the annulus if a power of `4` is their quotient. -/
theorem annulusProj_eq_iff {z w : ℍ} :
    annulusProj z = annulusProj w ↔ ∃ n : ℤ, (z : ℂ) = 4 ^ n * w := by
  refine Quotient.eq.trans ?_
  constructor
  · rintro ⟨⟨_, n, rfl⟩, h⟩
    exact ⟨n.toAdd, by rw [← h]; exact coe_scaling_smul n w⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨_, Multiplicative.ofAdd n, rfl⟩,
      UpperHalfPlane.ext ((coe_scaling_smul (Multiplicative.ofAdd n) w).trans h.symm)⟩

/-- The annulus is covered by the upper half-plane. -/
theorem isQuotientCoveringMap_annulusProj : IsQuotientCoveringMap annulusProj scaling.range where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := fun A => continuous_const_smul (A : SL(2, ℝ))
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint := fun e => by
    have he : 0 < ‖(e : ℂ)‖ := norm_pos_iff.2 e.ne_zero
    have hc : Continuous fun w : ℍ => ‖(w : ℂ)‖ := UpperHalfPlane.continuous_coe.norm
    refine ⟨{w : ℍ | ‖(e : ℂ)‖ / 2 < ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < 2 * ‖(e : ℂ)‖},
      ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).mem_nhds
        ⟨half_lt_self he, lt_two_mul_self he⟩, ?_⟩
    rintro ⟨_, n, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, hw'⟩
    have h1 : ‖((scaling n • w : ℍ) : ℂ)‖ = 4 ^ n.toAdd * ‖(w : ℂ)‖ := by
      rw [coe_scaling_smul, norm_mul, norm_zpow]
      norm_num
    have h2 : ‖(e : ℂ)‖ / 2 < 4 ^ n.toAdd * ‖(w : ℂ)‖ := h1 ▸ hw'.1
    have h3 : 4 ^ n.toAdd * ‖(w : ℂ)‖ < 2 * ‖(e : ℂ)‖ := h1 ▸ hw'.2
    have h4 : (4 : ℝ) ^ n.toAdd < 4 ^ (1 : ℤ) := by
      rw [zpow_one]
      nlinarith [hw.1, hw.2]
    have h5 : (4 : ℝ) ^ (-1 : ℤ) < 4 ^ n.toAdd := by
      rw [zpow_neg_one]
      nlinarith [hw.1, hw.2]
    rw [zpow_lt_zpow_iff_right₀ (by norm_num)] at h4 h5
    have h6 : n = 1 := Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
    exact Subtype.ext ((congrArg scaling h6).trans (map_one scaling))

/-- The point `4 ^ t * I` of the imaginary axis. -/
def axisPoint (t : ℝ) : ℍ := ⟨⟨0, 4 ^ t⟩, by positivity⟩

/-- The scalings translate the parameter of the imaginary axis. -/
theorem scaling_smul_axisPoint (n : ℤ) (t : ℝ) :
    scaling (Multiplicative.ofAdd n) • axisPoint t = axisPoint (t + n) := by
  refine UpperHalfPlane.ext ((coe_scaling_smul _ _).trans ?_)
  have h : (4 : ℂ) ^ n = ((4 ^ n : ℝ) : ℂ) := by push_cast; rfl
  change (4 : ℂ) ^ n * ((⟨0, 4 ^ t⟩ : ℂ)) = ⟨0, 4 ^ (t + n)⟩
  rw [h, Complex.ext_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Real.rpow_add (by norm_num), Real.rpow_intCast, mul_comm]
  exact ⟨mul_comm _ _ |>.trans (mul_zero _), mul_comm _ _⟩

/-- The closed curve round the annulus under the imaginary axis. -/
def annulusCurve (z : Circle) : Annulus :=
  annulusProj (axisPoint (Complex.arg z / (2 * Real.pi)))

/-- Two points of the imaginary axis have the same image in the annulus if their parameters differ
by an integer. -/
theorem annulusProj_axisPoint_eq_iff {s t : ℝ} :
    annulusProj (axisPoint s) = annulusProj (axisPoint t) ↔ ∃ n : ℤ, s = t + n := by
  rw [annulusProj_eq_iff]
  refine exists_congr fun n => ?_
  have h : (4 : ℂ) ^ n = ((4 ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.ext_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  change (0 : ℝ) = 4 ^ n * 0 ∧ (4 : ℝ) ^ s = 4 ^ n * 4 ^ t ↔ _
  rw [mul_zero, eq_self_iff_true, true_and, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num),
    Real.rpow_right_inj (by norm_num) (by norm_num), add_comm]

/-- The curve round the annulus is covered by the imaginary axis. -/
theorem annulusCurve_exp (t : ℝ) :
    annulusCurve (Circle.exp (2 * Real.pi * t)) = annulusProj (axisPoint t) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t)))
  refine annulusProj_axisPoint_eq_iff.2 ⟨m, ?_⟩
  rw [hm]
  field_simp

/-- The curve round the annulus is simple. -/
theorem annulusCurve_injective : Function.Injective annulusCurve := by
  intro z w h
  obtain ⟨n, hn⟩ := annulusProj_axisPoint_eq_iff.1 h
  rw [← Circle.exp_arg z, ← Circle.exp_arg w, Circle.exp_eq_exp]
  refine ⟨n, ?_⟩
  field_simp at hn
  linarith

/-- A curve in the upper half-plane over the curve round the annulus is the imaginary axis, with
the parameter translated. -/
theorem exists_eq_axisPoint {γ : ℝ → ℍ} (hγ : Continuous γ)
    (h : ∀ t, annulusCurve (Circle.exp (2 * Real.pi * t)) = annulusProj (γ t)) :
    ∃ n : ℤ, ∀ t, γ t = axisPoint (t + n) := by
  have hp : ∀ t, annulusProj (γ t) = annulusProj (axisPoint t) := fun t => by
    rw [← h, annulusCurve_exp]
  obtain ⟨n, hn⟩ := annulusProj_eq_iff.1 (hp 0)
  have h0 : γ 0 = axisPoint (0 + n) := by
    rw [← scaling_smul_axisPoint]
    exact UpperHalfPlane.ext (hn.trans (coe_scaling_smul _ _).symm)
  have hc : Continuous fun t : ℝ => axisPoint (t + n) := by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    have : (fun t : ℝ => ((axisPoint (t + n) : ℍ) : ℂ)) =
        fun t : ℝ => (((4 : ℝ) ^ (t + n) : ℝ) : ℂ) * Complex.I := by
      funext t
      change (⟨0, 4 ^ (t + n)⟩ : ℂ) = _
      rw [Complex.ext_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      simp
    change Continuous fun t : ℝ => ((axisPoint (t + n) : ℍ) : ℂ)
    rw [this]
    simp only [Real.rpow_def_of_pos four_pos]
    fun_prop
  refine ⟨n, congrFun (isQuotientCoveringMap_annulusProj.isCoveringMap.eq_of_comp_eq
    hγ hc (funext fun t => (hp t).trans (annulusProj_axisPoint_eq_iff.2 ⟨-n, ?_⟩)) 0 h0)⟩
  push_cast
  ring

end Published2.Links
