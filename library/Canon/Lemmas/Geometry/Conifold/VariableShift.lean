/-
Conormals of a knot whose shift depends on the point of the normal plane.
-/
import Canon.Lemmas.Geometry.Conifold.Conormal

/-!
# Conormals with a variable shift

When the shift of the conormal of a knot along its velocity depends on the point of the normal
plane, the covectors still form a proper solid torus off the sphere, but no Lagrangian one.

* `ConifoldTransition.IsKnotFrame.isProperSolidTorus_variableShift`: the solid torus.
* `ConifoldTransition.IsKnotFrame.canonicalForm_variableShift`: the symplectic form does not vanish
  on it.
-/

open scoped ContDiff RealInnerProductSpace
open Real

noncomputable section

namespace ConifoldTransition.IsKnotFrame

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} (hF : IsKnotFrame γ T e₁ e₂) {c : ℂ → ℝ}
  (hc : ContDiff ℝ ∞ c)
include hF

/-- A shift without zeros keeps the covectors off the sphere. -/
theorem mem_variableShift (h0 : ∀ v, c v ≠ 0) (x : ℝ × ℂ) :
    displacedTorus γ T e₁ e₂ (c x.2) x ∈ cotangentSphere ∧
      (displacedTorus γ T e₁ e₂ (c x.2) x).2 ≠ 0 := by
  refine ⟨⟨(hF.inner_table x.1).1, (hF.inner_combination x.1 (c x.2) x.2.re x.2.im).1⟩, fun h => ?_⟩
  have h1 := hF.norm_sq_displacedTorus_snd (c x.2) x
  rw [h, norm_zero] at h1
  nlinarith [sq_nonneg ‖x.2‖, sq_pos_of_ne_zero (h0 x.2)]

include hc

/-- The differential has one more term, along the velocity. -/
theorem fderiv_variableShift (x u : ℝ × ℂ) :
    fderiv ℝ (fun x => displacedTorus γ T e₁ e₂ (c x.2) x) x u =
      fderiv ℝ (displacedTorus γ T e₁ e₂ (c x.2)) x u + (0, fderiv ℝ c x.2 u.2 • T x.1) := by
  have h0 := ((hF.contDiff_displacedTorus (c x.2)).differentiable (by simp) x).hasFDerivAt
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => (c y.2 - c x.2) • T y.1)
      (((fderiv ℝ c x.2).comp (.snd ℝ ℝ ℂ)).smulRight (T x.1)) x := by
    have h2 := (((hc.differentiable (by simp) x.2).hasFDerivAt.comp x
      hasFDerivAt_snd).sub_const (c x.2)).smul
        ((hF.contDiff_tangent.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst)
    refine h2.congr_fderiv ?_
    ext <;> simp
  have h3 := h0.add ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 4)) x).prodMk h1)
  rw [((h3.congr_of_eventuallyEq (.of_forall fun y => ?_)).fderiv :
    fderiv ℝ (fun x => displacedTorus γ T e₁ e₂ (c x.2) x) x = _)]
  · simp
  · refine Prod.ext (by simp [displacedTorus]) ?_
    simp only [displacedTorus, Pi.add_apply, Prod.snd_add]
    module

/-- **The solid torus.** -/
theorem isProperSolidTorus_variableShift :
    IsProperSolidTorus fun x => displacedTorus γ T e₁ e₂ (c x.2) x := by
  refine ⟨?_, fun t v => hF.displacedTorus_periodic (c v) t v, fun x => ?_,
    fun x y h => (hF.displacedTorus_eq h).2, fun r => ?_⟩
  · have h (f : ℝ → EuclideanSpace ℝ (Fin 4)) (hf : ContDiff ℝ ∞ f) :
        ContDiff ℝ ∞ fun x : ℝ × ℂ => f x.1 := hf.comp contDiff_fst
    exact (h _ hF.contDiff_curve).prodMk ((((hc.comp contDiff_snd).smul
      (h _ hF.contDiff_tangent)).add ((Complex.reCLM.contDiff.comp contDiff_snd).smul
        (h _ hF.contDiff_normal₁))).add ((Complex.imCLM.contDiff.comp contDiff_snd).smul
          (h _ hF.contDiff_normal₂)))
  · rw [injective_iff_map_eq_zero]
    intro u hu
    rw [hF.fderiv_variableShift hc, hF.fderiv_displacedTorus, Prod.mk_add_mk, Prod.mk_eq_zero,
      add_zero] at hu
    obtain ⟨h1, h2⟩ := hu
    have hu1 : u.1 = 0 := (smul_eq_zero.1 h1).resolve_right (hF.deriv_ne_zero x.1)
    rw [hu1, zero_smul, zero_add, add_comm, ← add_assoc] at h2
    obtain ⟨-, -, -, h3, h4⟩ := hF.inner_combination x.1 (fderiv ℝ c x.2 u.2) u.2.re u.2.im
    rw [h2, inner_zero_right] at h3 h4
    exact Prod.ext hu1 (Complex.ext h3.symm h4.symm)
  · refine ((Metric.isBounded_Icc (0 : ℝ) (2 * π)).prod
      (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r))).subset ?_
    rintro x ⟨hx, hn⟩
    refine ⟨hx, mem_closedBall_zero_iff.2 (le_trans ?_ ((norm_snd_le _).trans hn))⟩
    have h := hF.norm_sq_displacedTorus_snd (c x.2) x
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (h ▸ le_add_of_nonneg_left (sq_nonneg (c x.2)))

/-- **The symplectic form** on the direction of the knot and a direction `v` of the normal plane is
minus the derivative of the shift along `v`, times the speed. -/
theorem canonicalForm_variableShift (x : ℝ × ℂ) (v : ℂ) :
    canonicalForm (displacedTorus γ T e₁ e₂ (c x.2) x)
      ![fderiv ℝ (fun x => displacedTorus γ T e₁ e₂ (c x.2) x) x (1, 0),
        fderiv ℝ (fun x => displacedTorus γ T e₁ e₂ (c x.2) x) x (0, v)] =
      -(fderiv ℝ c x.2 v * ‖deriv γ x.1‖) := by
  rw [canonicalForm_apply, hF.fderiv_variableShift hc, hF.fderiv_variableShift hc,
    hF.fderiv_displacedTorus, hF.fderiv_displacedTorus]
  have h := (hF.inner_combination x.1 (fderiv ℝ c x.2 v) v.re v.im).2.2.1
  simp only [Prod.mk_add_mk, zero_smul, one_smul, add_zero, zero_add, inner_zero_right, zero_sub,
    neg_inj]
  rw [← h, add_comm, add_assoc]

end ConifoldTransition.IsKnotFrame
