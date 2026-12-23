/-
Images of pairs of a function and a self-dual two-form under the adjoint of the operator `(d*, d⁺)`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedKernel

/-!
# The adjoint of the operator `(d*, d⁺)`

The formal adjoint of the operator `(d*, d⁺)` on real one-forms takes a pair of a function and a
self-dual two-form to the sum of the gradient of the function and of the codifferential of the form.
The latter has neither divergence nor flux through the slices of cylindrical ends.

## Main results

* `FurtherProofs.InstantonKnot.divergence_eq_of_sum_adjoint`: the divergence.
* `FurtherProofs.InstantonKnot.IsEndSystem.integral_sub_gradient_eq_zero`: the flux.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {b w : M → PiLp 2 fun _ : Fin 4 => ℝ}
  (hb : (trivial T ℝ).values.IsSmooth b)
  (hw : ∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
    ((trivial T ℝ).values.deriv k b x) = w x)
include hb hw

/-- **The divergence** is that of the gradient of the function. -/
theorem divergence_eq_of_sum_adjoint [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    (hs : (trivial T ℝ).forms.IsSmooth w) : (trivial T ℝ).divergence w =
      (trivial T ℝ).divergence ((trivial T ℝ).gradient fun x => b x 0) := by
  have hf : (trivial T ℝ).IsSmooth fun x => b x 0 :=
    (trivial T ℝ).isParallel_values_proj.isSmooth hb
  have hc {a : M → PiLp 2 fun _ : Fin 4 => ℝ} (ha : (trivial T ℝ).forms.IsSmooth a) :
      Continuous ((trivial T ℝ).divergence a) :=
    (isSmooth_trivial.1 ((trivial T ℝ).isParallel_traceForm.isSmooth
      (isSmooth_gradient ha))).continuous
  refine (Continuous.ae_eq_iff_eq T.volume (hc hs) (hc (isSmooth_gradient hf))).1
    (ae_eq_of_integral_contMDiff_smul_eq I (hc hs).locallyIntegrable
      (hc (isSmooth_gradient hf)).locallyIntegrable fun g hg hgc => ?_)
  have hg' := isSmooth_trivial (T := T).2 hg
  have hgc' := hasCompactSupport_gradient (F := trivial T ℝ) hgc
  have h1 := (trivial T ℝ).integral_inner_divergence hg' (isSmooth_gradient hf) (.inl hgc)
  have h2 := (trivial T ℝ).integral_inner_divergence hf (isSmooth_gradient hg') (.inr hgc')
  have h3 := (trivial T ℝ).isParallelSymbol_valueSymbol.integral_inner (isSmooth_gradient hg') hb
    (.inl hgc')
  have h4 (x : M) : ⟪∑ k, valueSymbol ℝ k ((trivial T ℝ).forms.deriv k
      ((trivial T ℝ).gradient g) x), b x⟫ =
        ⟪b x 0, (trivial T ℝ).divergence ((trivial T ℝ).gradient g) x⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ, sum_valueSymbol_deriv_zero]
    simp only [sum_valueSymbol_deriv_succ, extDeriv_gradient_trivial hg.contMDiffAt, add_zero,
      inner_zero_left, Finset.sum_const_zero]
    exact real_inner_comm _ _
  have h5 := (trivial T ℝ).integral_inner_divergence hg' hs (.inl hgc)
  simp only [hw, h4] at h3
  simp only [real_inner_comm ((trivial T ℝ).gradient g _)] at h2
  exact (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)).trans ((h5.trans h3.symm).trans
    (h2.trans h1.symm) |>.trans (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The flux** through the slices of an end is that of the gradient of the function. -/
theorem IsEndSystem.integral_sub_gradient_eq_zero {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ}
    {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {k : κ} {t : ℝ} (ht : 0 < (Φ k).sign * t) :
    ∫ y, (w ((Φ k).map (t, y)) - (trivial T ℝ).gradient (fun x => b x 0) ((Φ k).map (t, y))) 0
      ∂(Φ k).frame.volume = 0 := by
  have hG : (trivial (Φ k).frame ℝ).cylinder.forms.IsIdentification (trivial T ℝ).values
      (Φ k).map := by
    rw [← cylinder_values, cylinder_trivial]
    exact (Φ k).isIdentification.trivial.values
  obtain ⟨h1, h2⟩ := h.isSmooth_sliceForm hG hb ht
  have h3 := (integral_divergence_trivial h1 (.of_compactSpace _)).2
  rw [← neg_eq_zero, ← integral_neg] at h3
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h3
  have h4 := (trivial T ℝ).isParallel_values_proj.deriv (hb.isDiffAt ((Φ k).map (t, y))) 0
  simp only [PiLp.projₗ_apply] at h4
  simp only [PiLp.sub_apply, gradient_apply, ← hw, divergence, h2, h4]
  generalize (trivial T ℝ).values.deriv = d
  simp [Fin.sum_univ_succ, adjoint_valueSymbol_apply, symbolMatrix, ContinuousLinearMap.adjoint_id]
  ring

end FurtherProofs.InstantonKnot
