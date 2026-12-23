/-
The field near a disc with a source, a sink and an invariant circle.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Plane

/-!
# The space model of a flow near a disc

On `ℂ × ℝ` consider the field with components `k (t + c i) z` and
`(1 - k) M + k (|z|² + t² - 1) / 2`, where `k` is the cut-off of the plane model in `|z|² + t²` and
`c` a function on the plane.  It turns the plane model about the vertical axis.  Its saddle becomes
an invariant circle on which the field is given by `c`.

## Main results

* `RimField.exists_flow`: the field has a smooth global flow;
* `RimField.hasDerivAt_plane`: squared radius and height of an orbit form an orbit of the plane.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff NNReal

namespace FurtherProofs.TautFoliation.RimField

/-- The squared radius and the height of a point. -/
def toPlane (p : ℂ × ℝ) : ℝ × ℝ := (Complex.normSq p.1, p.2)

/-- The field on the space. -/
def spaceField (ε M : ℝ) (c : ℂ → ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  ((cut ε (level (toPlane p)) : ℂ) * (p.2 + c p.1 * I) * p.1, lift ε M (level (toPlane p)))

variable {ε M : ℝ} {c : ℂ → ℝ}

theorem contDiff_toPlane : ContDiff ℝ ∞ toPlane := by
  have h : toPlane = fun p : ℂ × ℝ => (‖p.1‖ ^ 2, p.2) := funext fun p => by
    rw [toPlane, Complex.normSq_eq_norm_sq]
  rw [h]
  exact (contDiff_fst.norm_sq ℝ).prodMk contDiff_snd

theorem contDiff_spaceField (ε M : ℝ) (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (spaceField ε M c) := by
  have h := contDiff_level.comp contDiff_toPlane
  have hr : ∀ {f : ℂ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p : ℂ) := fun hf =>
    Complex.ofRealCLM.contDiff.comp hf
  exact (((hr ((contDiff_cut ε).comp h)).mul
    ((hr contDiff_snd).add ((hr (hc.comp contDiff_fst)).mul contDiff_const))).mul
      contDiff_fst).prodMk ((contDiff_lift ε M).comp h)

/-- Off a ball the field is vertical. -/
theorem spaceField_eq (hε : 0 < ε) {p : ℂ × ℝ} (hp : 1 + 2 * ε ≤ level (toPlane p)) :
    spaceField ε M c p = (0, M) := by
  simp [spaceField, cut_eq_zero hε hp, lift_eq_of_le hε hp]

/-- The field has a smooth global flow. -/
theorem exists_flow (hε : 0 < ε) (M : ℝ) (hc : ContDiff ℝ ∞ c) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun s => Θ s x) (spaceField ε M c (Θ t x)) t) ∧
      ∀ s t x, Θ (s + t) x = Θ s (Θ t x) := by
  set w : ℂ × ℝ → ℂ × ℝ := fun p => spaceField ε M c p - (0, M)
  have hw : ContDiff ℝ ∞ w := (contDiff_spaceField ε M hc).sub contDiff_const
  have hs : HasCompactSupport w := by
    refine HasCompactSupport.intro (K := (Metric.closedBall 0 (1 + 2 * ε) ×ˢ
      Metric.closedBall 0 (1 + 2 * ε) : Set (ℂ × ℝ)))
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) fun p hp => ?_
    refine sub_eq_zero.2 (spaceField_eq hε ?_)
    by_contra! h
    have h' : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 + 2 * ε := by
      rwa [← Complex.normSq_eq_norm_sq]
    refine hp ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      by_contra! h2
      nlinarith [sq_nonneg p.2]
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      by_contra! h2
      nlinarith [sq_abs p.2, sq_nonneg ‖p.1‖]
  obtain ⟨K, C, hK, hC⟩ := SmoothFlow.exists_lipschitzWith_bound (hw.of_le (by simp)) hs
  have hv : spaceField ε M c = fun p => w p + (0, M) := funext fun p => (sub_add_cancel _ _).symm
  refine SmoothFlow.exists_contDiff_flow_of_bounded (contDiff_spaceField ε M hc)
    (K := K) (C := C + ‖((0, M) : ℂ × ℝ)‖₊) ?_ fun p => ?_
  · rw [hv]
    simpa using hK.add (LipschitzWith.const ((0, M) : ℂ × ℝ))
  · rw [hv]
    exact (norm_add_le _ _).trans (add_le_add (hC p) le_rfl)

/-- The squared radius and the height along an orbit form an orbit of the plane field. -/
theorem hasDerivAt_plane {γ : ℝ → ℂ × ℝ} {τ : ℝ} (hγ : HasDerivAt γ (spaceField ε M c (γ τ)) τ) :
    HasDerivAt (fun σ => toPlane (γ σ)) (planeField ε M (toPlane (γ τ))) τ := by
  have h1 : HasDerivAt (fun σ => (γ σ).1) (spaceField ε M c (γ τ)).1 τ :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := γ τ)).comp_hasDerivAt τ hγ
  have h2 : HasDerivAt (fun σ => (γ σ).2) (spaceField ε M c (γ τ)).2 τ :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := γ τ)).comp_hasDerivAt τ hγ
  have hre := (Complex.reCLM.hasFDerivAt (x := (γ τ).1)).comp_hasDerivAt τ h1
  have him := (Complex.imCLM.hasFDerivAt (x := (γ τ).1)).comp_hasDerivAt τ h1
  refine HasDerivAt.prodMk (((hre.mul hre).add (him.mul him)).congr_deriv ?_) h2
  simp only [spaceField, toPlane, Complex.normSq_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Function.comp_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- A point of the axis is the limit if squared radius and height converge to it. -/
theorem tendsto_axis {l : Filter ℝ} {γ : ℝ → ℂ × ℝ} {y : ℝ}
    (h : Tendsto (fun τ => toPlane (γ τ)) l (𝓝 (0, y))) : Tendsto γ l (𝓝 (0, y)) := by
  refine Tendsto.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    ((continuous_snd.tendsto _).comp h)
  have h1 := (Real.continuous_sqrt.tendsto _).comp ((continuous_fst.tendsto _).comp h)
  rw [Real.sqrt_zero] at h1
  exact h1

end FurtherProofs.TautFoliation.RimField

end
