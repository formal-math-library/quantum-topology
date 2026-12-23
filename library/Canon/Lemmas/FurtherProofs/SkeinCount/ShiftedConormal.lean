/-
The shifted conormal of a knot, far out at the ends of the resolved conifold.
-/
import Canon.Lemmas.Geometry.Conifold.EndTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.MoserFamily
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The shifted conormal at the ends

The conormal of a knot, shifted by `e^τ` in the direction of the knot, lies for large `τ` in the
chart at the ends.  Moser's isotopy carries it to a Lagrangian of the resolved conifold.

## Main definitions and results

* `SkeinCount.shiftedPoint`: the shifted conormal in the chart.
* `SkeinCount.IsChartIsotopy.form_endMap`: the Kähler form along it.
* `SkeinCount.IsChartIsotopy.injective_fderiv_endMap`,
  `SkeinCount.IsChartIsotopy.exists_eq_add_of_endMap_eq`: far out the chart followed by the isotopy
  is an injective immersion up to the period.
-/

open Filter Real Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace SkeinCount

open ConifoldTransition

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} {r ε C s₀ : ℝ}
  {Φ : ℝ → ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ} {τ : ℝ}

/-- The conormal, shifted by `e^τ`, in the chart at the ends. -/
def shiftedPoint (τ : ℝ) (x : ℝ × ℂ) : ℝ × ℂ × ℝ × ℂ :=
  endPoint τ (x.1, exp (-τ) • x.2)

/-- The shifted conormal is smooth. -/
theorem contDiff_shiftedPoint (τ : ℝ) : ContDiff ℝ ∞ (shiftedPoint τ) :=
  (contDiff_endPoint τ).comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))

/-- The shifted conormal in the cotangent bundle of the sphere. -/
theorem chartMap_shiftedPoint (hF : IsKnotFrame γ T e₁ e₂) (τ : ℝ) (x : ℝ × ℂ) :
    chartMap γ T e₁ e₂ (shiftedPoint τ x) =
      (γ x.1, exp τ • T x.1 + x.2.re • e₁ x.1 + x.2.im • e₂ x.1) := by
  refine (hF.chartMap_displaced τ x.1 (exp (-τ) • x.2)).trans (Prod.ext rfl ?_)
  simp only [liouvilleFlow, smul_add, smul_smul, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- The base point of the chart moves along the knot and across it. -/
theorem fst_fderiv_chartMap (hF : IsKnotFrame γ T e₁ e₂) {z : ℝ × ℂ × ℝ × ℂ} (hz : z.2.1 = 0)
    (n : ℝ × ℂ × ℝ × ℂ) : (fderiv ℝ (chartMap γ T e₁ e₂) z n).1 =
      n.1 • deriv γ z.1 + n.2.1.re • e₁ z.1 + n.2.1.im • e₂ z.1 := by
  have h1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt 0
      ((hF.contDiff_chartMap.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt n)
  refine (h1.unique ((hF.hasDerivAt_tube z.1 n.1 0 n.2.1).congr_of_eventuallyEq
    (.of_forall fun s => ?_))).trans (by simp)
  simp [chartMap, hz]

/-- On the shifted conormal the canonical form pairs the first normal coordinate of the covector
with that of the base point. -/
theorem canonicalForm_shiftedPoint (hF : IsKnotFrame γ T e₁ e₂) (x : ℝ × ℂ)
    (n : ℝ × ℂ × ℝ × ℂ) : canonicalForm (chartMap γ T e₁ e₂ (shiftedPoint τ x))
      ![fderiv ℝ (chartMap γ T e₁ e₂) (shiftedPoint τ x) (fderiv ℝ (shiftedPoint τ) x (0, 1)),
        fderiv ℝ (chartMap γ T e₁ e₂) (shiftedPoint τ x) n] = n.2.1.re := by
  obtain ⟨-, -, h1, -, -, -, -, h2, -, h3⟩ := hF.inner_table x.1
  have h4 := ((hF.contDiff_chartMap.comp (contDiff_shiftedPoint τ)).differentiable (by simp)
    x).hasFDerivAt.hasLineDerivAt (0, 1)
  have h5 := (((hasDerivAt_id (0 : ℝ)).smul_const (e₁ x.1)).const_add
    (exp τ • T x.1 + x.2.re • e₁ x.1 + x.2.im • e₂ x.1))
  have h6 := h4.unique (((hasDerivAt_const 0 (γ x.1)).prodMk h5).congr_of_eventuallyEq
    (.of_forall fun s => by
      refine (chartMap_shiftedPoint hF τ _).trans (Prod.ext (by simp) ?_)
      simp [add_smul]
      abel))
  rw [fderiv_comp x (hF.contDiff_chartMap.differentiable (by simp) _)
    ((contDiff_shiftedPoint τ).differentiable (by simp) x)] at h6
  rw [← ContinuousLinearMap.comp_apply, h6, canonicalForm_apply, fst_fderiv_chartMap hF rfl,
    hF.deriv_eq]
  simp [inner_add_right, real_inner_smul_right, h1, h3, real_inner_comm, h2, shiftedPoint, endPoint]

namespace IsChartIsotopy

variable (hF : IsKnotFrame γ T e₁ e₂) (hΦ : IsChartIsotopy η γ T e₁ e₂ r ε C s₀ Φ)
include hΦ

/-- The map at the end of the isotopy is smooth. -/
theorem contDiff_one : ContDiff ℝ ∞ (Φ 1) :=
  hΦ.contDiff.comp (contDiff_const.prodMk contDiff_id)

include hF

/-- The Kähler form at the image of the shifted conormal: the first normal coordinate of the
covector is paired with that of the base point. -/
theorem form_endMap (hτ : s₀ ≤ τ) (x : ℝ × ℂ) (n : ℝ × ℂ × ℝ × ℂ) :
    η (endMap γ T e₁ e₂ (Φ 1 (shiftedPoint τ x)))
      ![fderiv ℝ (endMap γ T e₁ e₂ ∘ Φ 1) (shiftedPoint τ x) (fderiv ℝ (shiftedPoint τ) x (0, 1)),
        fderiv ℝ (endMap γ T e₁ e₂ ∘ Φ 1) (shiftedPoint τ x) n] = n.2.1.re := by
  set z := shiftedPoint τ x
  obtain ⟨h2, h3⟩ := endPoint_bounds τ (x.1, exp (-τ) • x.2)
  have h4 := hΦ.form_apply 1 (right_mem_Icc.2 zero_le_one) z rfl h3.le (hτ.trans h2)
    (fderiv ℝ (shiftedPoint τ) x (0, 1)) n
  rw [canonicalForm_shiftedPoint hF, one_smul, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    conifoldDiscrepancy_tangent η (hF.chartMap_mem _).1 (hF.chartMap_snd_ne_zero _)
      (hF.fderiv_chartMap_mem _ _) (hF.fderiv_chartMap_mem _ _), add_sub_cancel] at h4
  rw [← h4, fderiv_comp z (hF.contDiff_endMap.differentiable (by simp) _)
    (hΦ.contDiff_one.differentiable (by simp) z), hF.fderiv_endMap]
  rfl

omit hF in
/-- Far out the isotopy does not leave the chart. -/
theorem norm_one_lt {σ : ℝ} (hσ : C * exp (-ε * σ) ≤ r / 4) {z : ℝ × ℂ × ℝ × ℂ}
    (hz : ‖z.2.1‖ ≤ r / 4) (hs : σ ≤ z.2.2.1) : ‖(Φ 1 z).2.1‖ < r := by
  have h1 : FlowDecay.weight ε chartRadial z ≤ exp (-ε * σ) := exp_le_exp.2
    (mul_le_mul_of_nonpos_left (hs.trans (le_max_left _ 0)) (neg_nonpos.2 hΦ.rate_pos.le))
  have h2 : ‖(Φ 1 z).2.1 - z.2.1‖ ≤ r / 4 :=
    ((IsKnotFrame.coordinate_norm_le (Φ 1 z - z)).1.trans (hΦ.norm_sub_le 1 z)).trans
      ((mul_le_mul_of_nonneg_left h1 hΦ.bound_nonneg).trans hσ)
  linarith [norm_le_norm_add_norm_sub' (Φ 1 z).2.1 z.2.1, hΦ.radius_pos]

/-- Far out the chart followed by the isotopy is an immersion in the resolved conifold. -/
theorem injective_fderiv_endMap {σ : ℝ} (hσ : C * exp (-ε * σ) ≤ r / 4) {z : ℝ × ℂ × ℝ × ℂ}
    (hz : ‖z.2.1‖ ≤ r / 4) (hs : σ ≤ z.2.2.1) :
    Function.Injective (fderiv ℝ (endMap γ T e₁ e₂ ∘ Φ 1) z) := by
  rw [fderiv_comp z (hF.contDiff_endMap.differentiable (by simp) _)
    (hΦ.contDiff_one.differentiable (by simp) z)]
  exact (hF.injective_fderiv_endMap (hΦ.injective_fderiv_chartMap _
    (hΦ.norm_one_lt hσ hz hs))).comp (hΦ.injective_fderiv 1 z)

/-- Far out the chart followed by the isotopy is injective up to the period. -/
theorem exists_eq_add_of_endMap_eq {σ : ℝ} (hσ : C * exp (-ε * σ) ≤ r / 4) {z z' : ℝ × ℂ × ℝ × ℂ}
    (hz : ‖z.2.1‖ ≤ r / 4) (hs : σ ≤ z.2.2.1) (hz' : ‖z'.2.1‖ ≤ r / 4) (hs' : σ ≤ z'.2.2.1)
    (h : endMap γ T e₁ e₂ (Φ 1 z) = endMap γ T e₁ e₂ (Φ 1 z')) :
    ∃ k : ℤ, z = z' + k • ((2 * π, 0, 0, 0) : ℝ × ℂ × ℝ × ℂ) := by
  obtain ⟨h2, k, hk⟩ := hΦ.eq_of_chartMap_eq _ _ (hΦ.norm_one_lt hσ hz hs)
    (hΦ.norm_one_lt hσ hz' hs') (hF.chartMap_eq_of_endMap_eq h)
  refine ⟨k, hΦ.injective 1 ?_⟩
  rw [apply_add_zsmul (hΦ.apply_add 1)]
  exact Prod.ext (by simp; linarith) (by simp [h2, Prod.smul_mk])

/-- The coordinate `s` is bounded on bounded subsets of the resolved conifold. -/
theorem exp_le_of_norm_endMap_le {z : ℝ × ℂ × ℝ × ℂ} {ρ : ℝ}
    (h : ‖endMap γ T e₁ e₂ (Φ 1 z)‖ ≤ ρ) : exp z.2.2.1 ≤ ρ ^ 2 * exp C := by
  have h1 := sum_normSq_conifoldMap (hF.chartMap_mem (Φ 1 z)).1 (hF.chartMap_snd_ne_zero (Φ 1 z))
  have hb : ∀ i j, Complex.normSq ((endMap γ T e₁ e₂ (Φ 1 z)).2 i j) ≤ ρ ^ 2 := fun i j => by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (((norm_le_pi_norm _ j).trans
      (norm_le_pi_norm _ i)).trans ((norm_snd_le _).trans h)) 2
  have h2 : exp (Φ 1 z).2.2.1 ≤ ρ ^ 2 := by
    rw [(hF.chartMap_mem (Φ 1 z)).2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h1
    have h3 := add_le_add (add_le_add (hb 0 0) (hb 0 1)) (add_le_add (hb 1 0) (hb 1 1))
    linarith [h1.symm.trans_le h3]
  have h3 : |(Φ 1 z - z).2.2.1| ≤ C := ((IsKnotFrame.coordinate_norm_le _).2.trans
    (hΦ.norm_sub_le 1 z)).trans (mul_le_of_le_one_right hΦ.bound_nonneg
      (FlowDecay.weight_le_one hΦ.rate_pos.le _ _))
  have h4 : z.2.2.1 ≤ (Φ 1 z).2.2.1 + C := by
    simp only [Prod.snd_sub, Prod.fst_sub] at h3
    linarith [(abs_le.1 h3).1]
  refine (exp_le_exp.2 h4).trans ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right h2 (exp_pos C).le

end IsChartIsotopy

end SkeinCount
