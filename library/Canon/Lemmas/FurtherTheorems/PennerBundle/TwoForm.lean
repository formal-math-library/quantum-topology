/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TwistPants
import Canon.Lemmas.Teichmuller.LambdaTwoForm.WeilPetersson
import Canon.Lemmas.Teichmuller.PantsSystemExists
import Canon.Teichmuller.TwistCoordinate.DecoratedForm
import Canon.Teichmuller.TwoFormPullback

/-!
# The two-form of an ideal triangulation does not depend on the triangulation

Two ideal triangulations of a punctured surface that orient it alike have one two-form: the change
of lambda lengths pulls the form of the second back to that of the first.  Both are half the
Weil–Petersson form.

## Main results

* `FurtherTheorems.PennerBundle.triangleTwoForm_eq_neg_lambdaTwoForm`: the clockwise sum over the
  faces is the negative of the exchange two-form.
* `FurtherTheorems.PennerBundle.pullbackTwoForm_triangleTwoForm`: the change of lambda lengths keeps
  the form.
-/

open Topology Filter Teichmuller

namespace FurtherTheorems.PennerBundle

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E F' E' : Type*} [Fintype F] [Fintype E] [Fintype F'] [Fintype E']

/-- The clockwise sum over the faces is the negative of the exchange two-form. -/
theorem triangleTwoForm_eq_neg_lambdaTwoForm [DecidableEq E] (T : Surface.IdealTriangulation S F E)
    (y v w : E → ℝ) : triangleTwoForm T y v w = -lambdaTwoForm T y v w := by
  rw [lambdaTwoForm_eq_sum_side_wedges, triangleTwoForm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [dlogWedge, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, zero_add]
  ring

/-- **The change of lambda lengths keeps the two-form**, for two triangulations with the same
positive charts. -/
theorem pullbackTwoForm_triangleTwoForm (hS : Surface.IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) (T : Surface.IdealTriangulation S F E)
    (T' : Surface.IdealTriangulation S F' E')
    (hT : FurtherTheory.positiveCharts T' = FurtherTheory.positiveCharts T)
    {Φ : (E → ℝ) → E' → ℝ}
    (hΦ : ∀ x : DecoratedSpace ι, Φ (fun e => x.lambdaLength (T.edgeSet e)) =
      fun e => x.lambdaLength (T'.edgeSet e)) {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    DifferentiableAt ℝ Φ y ∧ ∀ v w,
      pullbackTwoForm Φ (triangleTwoForm T') y v w = triangleTwoForm T y v w := by
  classical
  obtain ⟨m, c, hc⟩ := exists_isPantsSystem hS hgn
  obtain ⟨-, -, ⟨aR, aL, τ, hτ⟩, hform⟩ :=
    Teichmuller.FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc
  obtain ⟨-, -, -, hform'⟩ :=
    Teichmuller.FurtherTheory.exists_twistFunction_and_formula_of_pants hS T' c hc
  obtain ⟨X₀, hX₀, hx₀⟩ := hform aR aL τ hτ
  obtain ⟨Y₀, hY₀, hy₀⟩ := hform' aR aL τ (by rwa [hT])
  obtain ⟨X, hX, hx⟩ := exists_pullback_eq_lambdaTwoForm T c _ hX₀ hx₀
  obtain ⟨Y, hY, hy'⟩ := exists_pullback_eq_lambdaTwoForm T' c _ hY₀ hy₀
  obtain ⟨Φ₀, hΦ₀, hd⟩ := exists_change_lambdaTwoForm hS T T' (by norm_num) c _ hX hY
    (fun x => (hx x).2) hy'
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength (j := ι) hS T
  have h2 : (0 : ℝ) < √2 := by positivity
  -- near `y` the map is `Φ₀` in coordinates without the factor `√2`
  have hpt : ∀ z : E → ℝ, (∀ e, 0 < z e) → ∃ x : DecoratedSpace ι,
      (fun e => Real.exp (x.signedLength (T.edgeSet e) / 2)) = (√2)⁻¹ • z := fun z hz =>
    ⟨Ψ.symm fun e => ⟨(√2)⁻¹ * z e, mul_pos (inv_pos.2 h2) (hz e)⟩, funext fun e => by
      rw [← hΨ, Ψ.apply_symm_apply]
      rfl⟩
  have hval : ∀ z : E → ℝ, (∀ e, 0 < z e) → Φ z = √2 • Φ₀ ((√2)⁻¹ • z) := fun z hz => by
    obtain ⟨x, hx⟩ := hpt z hz
    have hz' : z = fun e => x.lambdaLength (T.edgeSet e) := by
      funext e
      have := congrFun hx e
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [DecoratedSpace.lambdaLength, this, mul_inv_cancel_left₀ h2.ne']
    rw [← hx, hΦ₀]
    conv_lhs => rw [hz', hΦ]
    rfl
  obtain ⟨x, hx⟩ := hpt y hy
  obtain ⟨hd, hv⟩ := hd x
  rw [← hΦ₀, hx] at hv
  rw [hx] at hd
  have hev : Φ =ᶠ[𝓝 y] fun z => √2 • Φ₀ ((√2)⁻¹ • z) := by
    have h : ∀ᶠ z in 𝓝 y, ∀ e, 0 < z e := eventually_all.2 fun e =>
      ((continuous_apply e).tendsto y).eventually_const_lt (hy e)
    filter_upwards [h] with z hz using hval z hz
  have hderiv : HasFDerivAt Φ (√2 • (fderiv ℝ Φ₀ ((√2)⁻¹ • y)).comp
      ((√2)⁻¹ • ContinuousLinearMap.id ℝ (E → ℝ))) y := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    exact (hd.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul (√2)⁻¹)).const_smul √2
  refine ⟨hderiv.differentiableAt, fun v w => ?_⟩
  rw [pullbackTwoForm, hderiv.fderiv, hval y hy, triangleTwoForm_eq_neg_lambdaTwoForm,
    triangleTwoForm_eq_neg_lambdaTwoForm]
  congr 1
  have := lambdaTwoForm_const_mul T' (Φ₀ ((√2)⁻¹ • y)) (fderiv ℝ Φ₀ ((√2)⁻¹ • y) ((√2)⁻¹ • v))
    (fderiv ℝ Φ₀ ((√2)⁻¹ • y) ((√2)⁻¹ • w)) h2.ne'
  refine (this.trans (hv _ _)).trans ?_
  exact lambdaTwoForm_const_mul T y v w (inv_pos.2 h2).ne'

end FurtherTheorems.PennerBundle
