/-
Invertible real-linear maps of the complex plane.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Invertible real-linear maps of the complex plane

A real-linear map of the plane is `z ↦ a z + b z̄` and its determinant is `‖a‖² - ‖b‖²`.  So the
loop of directions of an invertible one has degree the sign of the determinant, and two of them
with one sign are joined by a smooth path of such maps.

## Main definitions

* `HandleCalculus.Wall.planeSign`: the sign of the determinant.

## Main results

* `HandleCalculus.Wall.degree_dir_eq_planeSign`: the degree of the directions.
* `HandleCalculus.Wall.exists_planePath`: the path.
-/

open Set Complex
open Jordan (dir)
open scoped ContDiff ComplexConjugate

noncomputable section

namespace HandleCalculus.Wall

/-- The map `z ↦ a z + b z̄`. -/
private def planeLin (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- The value of that map. -/
private theorem planeLin_apply (a b z : ℂ) : planeLin a b z = a * z + b * conj z := by
  simp [planeLin]

/-- Its determinant. -/
private theorem det_planeLin (a b : ℂ) : (planeLin a b).det = normSq a - normSq b := by
  show LinearMap.det (planeLin a b : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, planeLin_apply, normSq_apply]
  ring

/-- Every real-linear map of the plane is of that form. -/
private theorem exists_planeLin (A : ℂ →L[ℝ] ℂ) : ∃ a b, A = planeLin a b := by
  refine ⟨(A 1 - I * A I) / 2, (A 1 + I * A I) / 2, ContinuousLinearMap.ext fun z => ?_⟩
  have h : A z = z.re * A 1 + z.im * A I := by
    conv_lhs => rw [show z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I by simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [planeLin_apply, h]
  apply Complex.ext <;> simp <;> ring

/-- The sign of the determinant of a real-linear map of the plane. -/
def planeSign (A : ℂ →L[ℝ] ℂ) : ℤ := if 0 < A.det then 1 else -1

/-- A unit multiple of a point of the circle has the expected direction. -/
private theorem dir_mul_coe {a : ℂ} (ha : a ≠ 0) (u : Circle) : dir (a * u) = dir a * u := by
  have h : a * u = (‖a‖ : ℂ) * ((dir a * u : Circle) : ℂ) := by
    rw [Circle.coe_mul, ← mul_assoc, Jordan.norm_mul_dir ha]
  rw [h, Jordan.dir_ofReal_mul (norm_pos_iff.2 ha)]

/-- **The directions of an invertible linear map wind by the sign of its determinant.** -/
theorem degree_dir_eq_planeSign {A : ℂ →L[ℝ] ℂ} (hA : A.det ≠ 0)
    (hc : Continuous fun u : Circle => dir (A u)) :
    Circle.degree ⟨_, hc⟩ = planeSign A := by
  obtain ⟨a, b, rfl⟩ := exists_planeLin A
  rw [planeSign, det_planeLin, normSq_eq_norm_sq, normSq_eq_norm_sq] at *
  have hn : ∀ u : Circle, ‖conj (u : ℂ)‖ = 1 := fun u => by rw [RCLike.norm_conj, Circle.norm_coe]
  by_cases h : 0 < ‖a‖ ^ 2 - ‖b‖ ^ 2
  · have hlt : ‖b‖ < ‖a‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a) (by linarith)
    have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt hlt)
    have hne : ∀ (t : unitInterval) (u : Circle),
        a * u + ((1 - t : ℝ) : ℂ) * b * conj (u : ℂ) ≠ 0 := fun t u h0 => by
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      rw [norm_neg, norm_mul, norm_mul, norm_mul, hn, Circle.norm_coe, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)] at h1
      nlinarith [t.2.1, norm_nonneg b]
    rw [if_pos h, ← Circle.degree_id]
    have e : Circle.degree ⟨fun u : Circle => dir a * u, by fun_prop⟩ =
        Circle.degree (ContinuousMap.id Circle) := by
      have h2 := Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle (dir a))
        (ContinuousMap.id Circle) 1 1
      simp only [zpow_one, ContinuousMap.const_apply, ContinuousMap.id_apply, one_mul,
        Circle.degree_const, zero_add] at h2
      exact h2
    rw [← e]
    exact Circle.degree_eq_of_homotopic ⟨{
      toFun := fun q => dir (a * q.2 + ((1 - q.1 : ℝ) : ℂ) * b * conj (q.2 : ℂ))
      continuous_toFun := Jordan.continuousOn_dir.comp_continuous (by fun_prop)
        fun q => hne q.1 q.2
      map_zero_left := fun u => by simp [planeLin_apply]
      map_one_left := fun u => by simp [dir_mul_coe ha] }⟩
  · have hlt : ‖a‖ < ‖b‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg b) (by
      rcases (not_lt.1 h).lt_or_eq with h' | h'
      · linarith
      · exact absurd h' hA)
    have hb : b ≠ 0 := norm_pos_iff.1 ((norm_nonneg a).trans_lt hlt)
    have hne : ∀ (t : unitInterval) (u : Circle),
        ((1 - t : ℝ) : ℂ) * a * u + b * conj (u : ℂ) ≠ 0 := fun t u h0 => by
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      rw [norm_neg, norm_mul, norm_mul, norm_mul, hn, Circle.norm_coe, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)] at h1
      nlinarith [t.2.1, norm_nonneg a]
    rw [if_neg h]
    have e : Circle.degree ⟨fun u : Circle => dir b * u ^ (-1 : ℤ),
        continuous_const.mul (continuous_zpow _)⟩ = -1 := by
      have h2 := Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle (dir b))
        (ContinuousMap.id Circle) 1 (-1)
      simp only [zpow_one, ContinuousMap.const_apply, ContinuousMap.id_apply,
        Circle.degree_const, Circle.degree_id, mul_zero, zero_add, mul_one] at h2
      exact h2
    rw [← e]
    exact Circle.degree_eq_of_homotopic ⟨{
      toFun := fun q => dir (((1 - q.1 : ℝ) : ℂ) * a * q.2 + b * conj (q.2 : ℂ))
      continuous_toFun := Jordan.continuousOn_dir.comp_continuous (by fun_prop)
        fun q => hne q.1 q.2
      map_zero_left := fun u => by simp [planeLin_apply]
      map_one_left := fun u => by
        simp [← Circle.coe_inv_eq_conj]
        rw [← Circle.coe_inv, dir_mul_coe hb] }⟩

/-- Two maps with dominant first coefficient are joined by such maps. -/
private theorem exists_path_of_lt {a₀ b₀ a₁ b₁ : ℂ} (h₀ : ‖b₀‖ < ‖a₀‖) (h₁ : ‖b₁‖ < ‖a₁‖) :
    ∃ a b : ℝ → ℂ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ (∀ t, ‖b t‖ < ‖a t‖) ∧
      (∀ t ≤ 0, a t = a₀ ∧ b t = b₀) ∧ ∀ t, 1 ≤ t → a t = a₁ ∧ b t = b₁ := by
  have ha₀ : a₀ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h₀)
  have ha₁ : a₁ ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h₁)
  let s : ℝ → ℝ := Real.smoothTransition
  let a : ℝ → ℂ := fun t => exp ((1 - s t : ℝ) * log a₀ + (s t : ℝ) * log a₁)
  let c : ℝ → ℂ := fun t => (1 - s t) • (b₀ / a₀) + s t • (b₁ / a₁)
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have ha : ContDiff ℝ ∞ a := ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs)).mul
    contDiff_const |>.add ((Complex.ofRealCLM.contDiff.comp hs).mul contDiff_const)).cexp
  have hc : ∀ t, ‖c t‖ < 1 := fun t => by
    refine mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 ?_ ?_
      (sub_nonneg.2 (Real.smoothTransition.le_one t)) (Real.smoothTransition.nonneg t)
        (sub_add_cancel _ _))
    · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 ha₀)]
      exact h₀
    · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 ha₁)]
      exact h₁
  refine ⟨a, fun t => a t * c t, ha, ha.mul (((contDiff_const.sub hs).smul contDiff_const).add
    (hs.smul contDiff_const)), fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 (exp_ne_zero _)) (hc t)
  · have h : s t = 0 := Real.smoothTransition.zero_of_nonpos ht
    simp [a, c, h, exp_log ha₀, mul_div_cancel₀ _ ha₀]
  · have h : s t = 1 := Real.smoothTransition.one_of_one_le ht
    simp [a, c, h, exp_log ha₁, mul_div_cancel₀ _ ha₁]

/-- **Two invertible linear maps of one sign are joined by a smooth path of invertible maps**,
constant before `0` and after `1`. -/
theorem exists_planePath {A B : ℂ →L[ℝ] ℂ} (h : 0 < A.det * B.det) :
    ∃ L : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ L ∧ (∀ t, (L t).det ≠ 0) ∧ (∀ t ≤ 0, L t = A) ∧
      ∀ t, 1 ≤ t → L t = B := by
  obtain ⟨a₀, b₀, rfl⟩ := exists_planeLin A
  obtain ⟨a₁, b₁, rfl⟩ := exists_planeLin B
  rw [det_planeLin, det_planeLin, normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq,
    normSq_eq_norm_sq] at h
  have hL : ∀ {a b : ℝ → ℂ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun t => planeLin (a t) (b t) := fun ha hb =>
    (ha.smul contDiff_const).add (hb.smul contDiff_const)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · obtain ⟨a, b, ha, hb, hlt, hz, ho⟩ := exists_path_of_lt
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a₀) (by linarith) : ‖b₀‖ < ‖a₀‖)
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a₁) (by linarith) : ‖b₁‖ < ‖a₁‖)
    refine ⟨fun t => planeLin (a t) (b t), hL ha hb, fun t => ?_,
      fun t ht => by simp [hz t ht], fun t ht => by simp [ho t ht]⟩
    rw [det_planeLin, normSq_eq_norm_sq, normSq_eq_norm_sq]
    nlinarith [hlt t, norm_nonneg (b t)]
  · obtain ⟨b, a, hb, ha, hlt, hz, ho⟩ := exists_path_of_lt
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg b₀) (by linarith) : ‖a₀‖ < ‖b₀‖)
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg b₁) (by linarith) : ‖a₁‖ < ‖b₁‖)
    refine ⟨fun t => planeLin (a t) (b t), hL ha hb, fun t => ?_,
      fun t ht => by simp [hz t ht], fun t ht => by simp [ho t ht]⟩
    rw [det_planeLin, normSq_eq_norm_sq, normSq_eq_norm_sq]
    nlinarith [hlt t, norm_nonneg (a t)]

end HandleCalculus.Wall
