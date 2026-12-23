/-
Functions that change along a vector field.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Functions that change along a vector field

If the derivative of a function along a `C¹` vector field is not zero at a point, then the function takes
smaller and greater values near the point.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] {X : ∀ x : M, TangentSpace I x}
  {g : M → ℝ} {x : M}

private theorem mem_closure_of_mfderiv_pos
    (hX : ContMDiffAt I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M)) x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) (hx : (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) g x (X x)) :
    x ∈ closure {y | g y < g x} ∧ x ∈ closure {y | g x < g y} := by
  obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0) hX
  have hc : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := hγ.continuousAt
  have hd : HasDerivAt (fun t => g (γ t)) (mfderiv I 𝓘(ℝ, ℝ) g (γ 0) (X (γ 0))) 0 := by
    have h₁ := hg.hasMFDerivAt.comp 0 hγ.self_of_nhds
    obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℝ, L = (mfderiv I 𝓘(ℝ, ℝ) g (γ 0)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ 0))) := ⟨_, rfl⟩
    have h₂ : HasFDerivAt (fun t => g (γ t)) L 0 := hL ▸ hasMFDerivAt_iff_hasFDerivAt.1 h₁
    refine h₂.hasDerivAt.congr_deriv ?_
    rw [hL]
    exact congrArg (mfderiv I 𝓘(ℝ, ℝ) g (γ 0)) (one_smul ℝ (X (γ 0)))
  have hs := hd.tendsto_slope.eventually_const_lt hx
  constructor
  · refine mem_closure_of_tendsto (hc.mono_left nhdsWithin_le_nhds : Tendsto γ (𝓝[<] 0) _) ?_
    filter_upwards [hs.filter_mono (nhdsWithin_mono 0 fun t (ht : t ∈ Iio 0) => (mem_Iio.1 ht).ne),
      self_mem_nhdsWithin] with t ht h0
    rw [slope_def_field, sub_zero] at ht
    exact sub_neg.1 ((div_pos_iff.1 ht).resolve_left fun h => (mem_Iio.1 h0).not_gt h.2).1
  · refine mem_closure_of_tendsto (hc.mono_left nhdsWithin_le_nhds : Tendsto γ (𝓝[>] 0) _) ?_
    filter_upwards [hs.filter_mono (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) => (mem_Ioi.1 ht).ne'),
      self_mem_nhdsWithin] with t ht h0
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right h0, sub_pos] at ht
    exact ht

/-- If a function changes along the field at `x`, it takes smaller and greater values near `x`. -/
theorem mem_closure_of_mfderiv_ne_zero
    (hX : ContMDiffAt I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I M)) x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) (hx : mfderiv I 𝓘(ℝ, ℝ) g x (X x) ≠ (0 : ℝ)) :
    x ∈ closure {y | g y < g x} ∧ x ∈ closure {y | g x < g y} := by
  rcases lt_or_gt_of_ne (α := ℝ) hx with hx | hx
  · have h₁ : (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) (-g) x (X x) := by
      rw [mfderiv_neg]
      exact neg_pos.2 hx
    simpa using (mem_closure_of_mfderiv_pos hX hg.neg h₁).symm
  · exact mem_closure_of_mfderiv_pos hX hg hx

end Published2.Morse
