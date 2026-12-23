/-
A cylinder function on the whole 3-sphere: the real part of the holonomy around the fibres of a
tube of great circles.
-/
import Canon.InstantonFloer.Perturbation
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The tube of great circles

The map `tubeCurve (τ, y) = γ(y) (cos τ + i sin τ)`, with `γ(y)` the normalisation of
`1 + y₀ j + y₁ k`, is an immersion of the solid torus in the 3-sphere whose circles have velocity
the left-invariant field `e₁`.  So the holonomy of `c θ` around each of them is
`cos 2πc - i sin 2πc`, and the cylinder function of its real part takes the value `cos 2πc`.
-/

open scoped Quaternion ContDiff
open Metric MeasureTheory

noncomputable section

namespace SingularInstanton

/-- The point `1 + y₀ j + y₁ k` of the affine plane that meets the fibres. -/
def tubeBase (y : EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] :=
  1 + y 0 • imUnit 1 + y 1 • imUnit 2

/-- The tube of great circles `(τ, y) ↦ γ(y) (cos τ + i sin τ)`. -/
def tubeCurve (_ : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] :=
  ‖tubeBase y‖⁻¹ • (tubeBase y * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0))

/-- The point `1 + y₀ j + y₁ k` is not zero. -/
theorem tubeBase_ne_zero (y : EuclideanSpace ℝ (Fin 2)) : tubeBase y ≠ 0 := by
  intro h
  have h1 := congrArg (fun w : ℍ[ℝ] => w.re) h
  simp [tubeBase, re_imUnit] at h1

/-- The point `1 + y₀ j + y₁ k` depends smoothly on `y`. -/
theorem contDiff_tubeBase : ContDiff ℝ ∞ tubeBase := by
  show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => 1 + y 0 • imUnit 1 + y 1 • imUnit 2
  fun_prop

/-- The tube lies on the sphere. -/
theorem norm_tubeCurve (j : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖tubeCurve j τ y‖ = 1 := by
  rw [tubeCurve, norm_smul, norm_mul, norm_cos_add_sin_imUnit, mul_one, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (tubeBase_ne_zero y))]

/-- The tube is smooth. -/
theorem contDiff_tubeCurve (j : Fin 1) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve j p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeBase p.2 :=
    contDiff_tubeBase.comp contDiff_snd
  exact ((h1.norm ℝ fun p => tubeBase_ne_zero _).inv
    fun p => norm_ne_zero_iff.2 (tubeBase_ne_zero _)).smul
      (h1.mul (((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
        ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const)))

/-- The unnormalised tube in its four components. -/
theorem tubeBase_mul_circle (y : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    tubeBase y * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0) =
      ⟨Real.cos τ, Real.sin τ, y 0 * Real.cos τ + y 1 * Real.sin τ,
        y 1 * Real.cos τ - y 0 * Real.sin τ⟩ := by
  have h0 : (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 := ⟨rfl, rfl, rfl⟩
  have h1 : (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 := ⟨rfl, rfl, rfl⟩
  have h2 : (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 := ⟨rfl, rfl, rfl⟩
  ext <;>
    simp [tubeBase, re_imUnit, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2] <;>
    ring

/-- The tube is an immersion. -/
theorem injective_fderiv_tubeCurve (j : Fin 1) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve j p.1 p.2) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨τ, y⟩ := p
  obtain ⟨dτ, dy⟩ := v
  have hn : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ‖tubeBase p.2‖) (τ, y) :=
    (((contDiff_tubeBase.comp contDiff_snd).norm ℝ fun p => tubeBase_ne_zero _).differentiable
      (by simp)) _
  have hw : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      tubeBase p.2 * (Real.cos p.1 • (1 : ℍ[ℝ]) + Real.sin p.1 • imUnit 0)) (τ, y) :=
    (((contDiff_tubeBase.comp contDiff_snd).mul
      (((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
        ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const))).differentiable (by simp)) _
  have hline : HasDerivAt (fun s : ℝ => ((τ + s * dτ, y + s • dy) : ℝ × EuclideanSpace ℝ (Fin 2)))
      (dτ, dy) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const dτ).const_add τ).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const dy).const_add y)
  have hq0 : HasDerivAt (fun s : ℝ => tubeCurve j (τ + s * dτ) (y + s • dy)) (0 : ℍ[ℝ]) 0 := by
    have hd := ((contDiff_tubeCurve j).differentiable (by simp) (τ, y)).hasFDerivAt
    have h := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    rwa [hv] at h
  have hm0 := hn.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, HasDerivAt (fun s : ℝ =>
      tubeBase (y + s • dy) *
        (Real.cos (τ + s * dτ) • (1 : ℍ[ℝ]) + Real.sin (τ + s * dτ) • imUnit 0))
      (lam • tubeCurve j τ y) 0 := by
    refine ⟨fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ‖tubeBase p.2‖) (τ, y) (dτ, dy), ?_⟩
    have h := hm0.smul hq0
    simp only [smul_zero, zero_add, Function.comp_apply, zero_mul, zero_smul, add_zero] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show _ = ‖tubeBase (y + s • dy)‖ • tubeCurve j (τ + s * dτ) (y + s • dy)
    rw [tubeCurve, smul_inv_smul₀ (norm_ne_zero_iff.2 (tubeBase_ne_zero _))]
  have ha : HasDerivAt (fun s : ℝ => τ + s * dτ) dτ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dτ).const_add τ
  have hb : ∀ k : Fin 2, HasDerivAt (fun s : ℝ => (y + s • dy) k) (dy k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dy k)).const_add (y k)
  have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℍ[ℝ])).inner ℝ hlam
  have h1 := (hasDerivAt_const (0 : ℝ) (imUnit 0)).inner ℝ hlam
  have h2 := (hasDerivAt_const (0 : ℝ) (imUnit 1)).inner ℝ hlam
  have h3 := (hasDerivAt_const (0 : ℝ) (imUnit 2)).inner ℝ hlam
  have g0 : (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 := ⟨rfl, rfl, rfl⟩
  have g1 : (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 := ⟨rfl, rfl, rfl⟩
  have g2 : (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 := ⟨rfl, rfl, rfl⟩
  have cre : ∀ t x, (tubeBase x * (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0)).re =
      Real.cos t := fun t x => by rw [tubeBase_mul_circle]
  have cI : ∀ t x, (tubeBase x * (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0)).imI =
      Real.sin t := fun t x => by rw [tubeBase_mul_circle]
  have cJ : ∀ t x, (tubeBase x * (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0)).imJ =
      x 0 * Real.cos t + x 1 * Real.sin t := fun t x => by rw [tubeBase_mul_circle]
  have cK : ∀ t x, (tubeBase x * (Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • imUnit 0)).imK =
      x 1 * Real.cos t - x 0 * Real.sin t := fun t x => by rw [tubeBase_mul_circle]
  simp only [inner_eq_components, tubeCurve, cre, cI, cJ, cK, re_imUnit, g0.1, g0.2.1, g0.2.2, g1.1, g1.2.1, g1.2.2, g2.1,
    g2.2.1, g2.2.2, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero, smul_eq_mul, one_mul, zero_mul, add_zero, zero_add] at h0 h1 h2 h3
  have e0 := h0.unique ((Real.hasDerivAt_cos _).comp (0 : ℝ) ha)
  have e1 := h1.unique ((Real.hasDerivAt_sin _).comp (0 : ℝ) ha)
  have e2 := h2.unique (((hb 0).mul ((Real.hasDerivAt_cos _).comp (0 : ℝ) ha)).add
    ((hb 1).mul ((Real.hasDerivAt_sin _).comp (0 : ℝ) ha)))
  have e3 := h3.unique (((hb 1).mul ((Real.hasDerivAt_cos _).comp (0 : ℝ) ha)).sub
    ((hb 0).mul ((Real.hasDerivAt_sin _).comp (0 : ℝ) ha)))
  simp only [Function.comp_apply, zero_mul, add_zero, zero_smul] at e0 e1 e2 e3
  have hcs := Real.cos_sq_add_sin_sq τ
  have hr : 0 < ‖tubeBase y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (tubeBase_ne_zero y))
  have hl : lam * ‖tubeBase y‖⁻¹ = 0 := by
    linear_combination Real.cos τ * e0 + Real.sin τ * e1 - (lam * ‖tubeBase y‖⁻¹) * hcs
  have hdτ : dτ = 0 := by
    linear_combination Real.sin τ * e0 - Real.cos τ * e1 - dτ * hcs
  have hlam0 : lam = 0 := (mul_eq_zero.1 hl).resolve_right hr.ne'
  rw [hdτ, hlam0] at e2 e3
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at e2 e3
  have hy0 : dy 0 = 0 := by
    linear_combination -Real.cos τ * e2 + Real.sin τ * e3 - dy 0 * hcs
  have hy1 : dy 1 = 0 := by
    linear_combination -Real.sin τ * e2 - Real.cos τ * e3 - dy 1 * hcs
  refine Prod.ext hdτ ?_
  ext k
  fin_cases k <;> assumption

/-- There are data of a cylinder function on the whole sphere with the real part of one
holonomy. -/
theorem exists_isCylinder_tube : ∃ μ : EuclideanSpace ℝ (Fin 2) → ℝ,
    IsCylinder (sphere 0 1) tubeCurve (fun w => (w 0).re) μ := by
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨φ.normed volume, contDiff_tubeCurve, fun j y τ => ?_, fun j τ y _ => ⟨?_, ?_⟩,
    fun j j' y _ => by rw [Subsingleton.elim j j'], ?_, fun g w hg => ?_, φ.contDiff_normed,
    φ.nonneg_normed, ⟨1 / 2, by norm_num, fun y hy => ?_⟩, φ.integral_normed⟩
  · simp [tubeCurve]
  · exact mem_sphere_zero_iff_norm.2 (norm_tubeCurve j τ y)
  · exact injective_fderiv_tubeCurve j (τ, y)
  · have h : ContDiff ℝ ∞ fun w : Fin 1 → ℍ[ℝ] => inner ℝ (1 : ℍ[ℝ]) (w 0) :=
      contDiff_const.inner ℝ (contDiff_apply ℝ ℍ[ℝ] 0)
    simpa [inner_eq_components] using h
  · show (g * w 0 * star g).re = (w 0).re
    have hsq : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hg, mul_one]
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    linear_combination (w 0).re * hsq
  · have hmem : y ∉ Function.support (φ.normed volume) := by
      rw [φ.support_normed_eq, mem_ball_zero_iff]
      exact not_lt.2 hy
    simpa [Function.mem_support] using hmem

/-- At the connection `c θ` the cylinder function of the tube takes the value `cos 2πc`. -/
theorem cylinderFunctional_tube {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hμ : ∫ y, μ y = 1) (c : ℝ) :
    cylinderFunctional tubeCurve (fun w => (w 0).re) μ (fun b _ => c • imUnit b) =
      Real.cos (c * (2 * Real.pi)) := by
  have hd : ∀ τ y, HasDerivAt (fun t => tubeCurve 0 t y) (tubeCurve 0 τ y * imUnit 0) τ := by
    intro τ y
    have h := (((Real.hasDerivAt_cos τ).smul_const (1 : ℍ[ℝ])).add
      ((Real.hasDerivAt_sin τ).smul_const (imUnit 0))).const_mul (tubeBase y)
    have e : tubeCurve 0 τ y * imUnit 0 = ‖tubeBase y‖⁻¹ •
        (tubeBase y * (-Real.sin τ • (1 : ℍ[ℝ]) + Real.cos τ • imUnit 0)) := by
      rw [tubeCurve, smul_mul_assoc, mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
        imUnit_mul_self, smul_neg, neg_smul]
      congr 2
      abel
    rw [e]
    exact h.const_smul ‖tubeBase y‖⁻¹
  have hh : ∀ y, holonomyAround (fun b _ => c • imUnit b) (fun τ => tubeCurve 0 τ y) =
      Real.cos (c * (2 * Real.pi)) • (1 : ℍ[ℝ]) - Real.sin (c * (2 * Real.pi)) • imUnit 0 := by
    intro y
    have ha : ∀ τ, alongCurve (fun b _ => c • imUnit b) (fun τ => tubeCurve 0 τ y) τ =
        c • imUnit 0 := fun τ => by
      simp only [alongCurve, (hd τ y).deriv, ← mul_assoc, star_mul_of_norm_eq_one
        (norm_tubeCurve 0 τ y), one_mul]
      have h1 : (imUnit 0).imI = 1 := rfl
      have h2 : (imUnit 0).imJ = 0 := rfl
      have h3 : (imUnit 0).imK = 0 := rfl
      rw [h1, h2, h3, one_smul, zero_smul, zero_smul, add_zero, add_zero]
    refine holonomyAround_eq_of_solution (K := |c|)
      (u := fun τ : ℝ => Real.cos (c * τ) • (1 : ℍ[ℝ]) - Real.sin (c * τ) • imUnit 0)
      (fun τ _ => ?_) (by simp) (fun τ => ?_)
    · rw [ha, norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs]
    · rw [ha]
      exact hasDerivAt_cos_sub_sin (imUnit_mul_self 0) c τ
  simp only [cylinderFunctional, hh]
  rw [integral_const_mul, hμ, mul_one]
  simp [re_imUnit]

end SingularInstanton
