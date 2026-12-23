/-
Non-degenerate critical points of functions of one variable, with derivatives.
-/
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Manifold.Morse
import Canon.Published3.Analysis.MorseOnLine

/-!
# Non-degenerate critical points on the line

## Main results

* `Published3.hasNondegenerateCriticalPoints_iff_deriv`: the condition in terms of the first two
  derivatives.
* `Published3.HasNondegenerateCriticalPoints.comp_left`: composition with a function whose
  derivative does not vanish.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The critical points of a differentiable function of one variable are non-degenerate exactly if
the second derivative does not vanish where the first does. -/
theorem hasNondegenerateCriticalPoints_iff_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    HasNondegenerateCriticalPoints f ↔ ∀ x, deriv f x = 0 → deriv (deriv f) x ≠ 0 := by
  refine forall_congr' fun x => ?_
  have h0 : Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) f x ↔ deriv f x = 0 := by
    rw [Manifold.isCriticalPoint_iff_fderiv, and_iff_right (hf x), ContinuousLinearMap.ext_ring_iff]
    rfl
  rw [h0]
  refine imp_congr_right fun h => ?_
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv, ← Manifold.isCriticalPoint_iff_fderiv,
    and_iff_right (h0.2 h)]
  simp only [SecondDerivative.fderiv_fderiv_real, mul_ne_zero_iff]
  exact ⟨fun h => (h 1 one_ne_zero).choose_spec.2, fun h u hu => ⟨1, ⟨hu, one_ne_zero⟩, h⟩⟩

/-- Composition with a function whose derivative does not vanish keeps the critical points
non-degenerate. -/
theorem HasNondegenerateCriticalPoints.comp_left {f g : ℝ → ℝ} (h : HasNondegenerateCriticalPoints f)
    (hf : ContDiff ℝ ∞ f) (hg : ∀ t, ContDiffAt ℝ ∞ g (f t)) (hd : ∀ t, deriv g (f t) ≠ 0) :
    HasNondegenerateCriticalPoints fun t => g (f t) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_infty_iff_deriv.1 hf).2).differentiable (by simp)
  have hg1 : ∀ t, DifferentiableAt ℝ g (f t) := fun t => (hg t).differentiableAt (by simp)
  have hg2 : ∀ t, DifferentiableAt ℝ (deriv g) (f t) := fun t => by
    have h1 := ((hg t).of_le (m := 2) (by norm_cast)).fderiv_right (m := 1) (by norm_num)
    exact (h1.clm_apply contDiffAt_const).differentiableAt (by simp)
  have e : deriv (fun t => g (f t)) = fun t => deriv g (f t) * deriv f t :=
    funext fun t => ((hg1 t).hasDerivAt.comp t (hf1 t).hasDerivAt).deriv
  rw [hasNondegenerateCriticalPoints_iff_deriv hf1] at h
  have hgf : Differentiable ℝ fun t => g (f t) := fun t => (hg1 t).comp t (hf1 t)
  rw [hasNondegenerateCriticalPoints_iff_deriv hgf]
  intro t ht
  rw [e] at ht ⊢
  have h1 : deriv f t = 0 := (mul_eq_zero.1 ht).resolve_left (hd t)
  have h2 := (((hg2 t).hasDerivAt.comp t (hf1 t).hasDerivAt).fun_mul (hf2 t).hasDerivAt).deriv
  rw [h1, mul_zero, zero_add] at h2
  exact fun h3 => mul_ne_zero (hd t) (h t h1) (h2.symm.trans h3)

end Published3
