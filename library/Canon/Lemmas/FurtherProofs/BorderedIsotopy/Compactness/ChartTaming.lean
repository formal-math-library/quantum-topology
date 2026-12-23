/-
Curves in a chart of a surface are quasiconformal over a compact set.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.ChartCoefficients
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ChartFamilies
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.BirthForm

/-!
# Taming in a chart

In a chart that preserves the orientation the derivative of a curve of a path of structures is
bounded by its determinant, with one constant for all curves over a compact part of the chart.

## Main results

* `BorderedFloer.Isotopy.exists_chart_taming`.
-/

open scoped Topology Manifold ContDiff ComplexConjugate
open Set Filter FloerAnalysis HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace BorderedFloer.Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
  {φ : OpenPartialHomeomorph S ℂ}

/-- **Taming in a chart.** -/
theorem exists_chart_taming (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : ℂ), v ≠ 0 →
      let w : ℂ := J t a v
      0 < (conj v * w).im)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    (hdet : ∀ a ∈ φ.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a)) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ φ.target) :
    ∃ c > 0, ∀ (f : ℂ → S) (t : ℝ) (z : ℂ), t ∈ Icc (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z Complex.I = J t (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (1 : ℂ)) →
      f z ∈ φ.source → φ (f z) ∈ K →
      c * gradNorm (fderiv ℝ (φ ∘ f) z) ≤ CPT.planeDet (fderiv ℝ (φ ∘ f) z) := by
  set F : ℝ × ℂ → (ℂ →L[ℝ] ℂ) := fun q => chartCoeff φ (fun _ => J q.1) (0, q.2)
  have hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ φ.target) := by
    have h := (Strips.contDiffOn_chartPath_family (B := ℝ) (P := fun _ => J) (U := univ)
      (fun x₀ => ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 x₀).comp
        contDiffOn_snd fun _ h => by simpa [PathSpace.chartDomain] using h.2) hφ).continuousOn
    exact h.comp (continuousOn_const (c := (0 : ℝ)).prodMk continuousOn_id)
      fun q hq => ⟨mem_univ _, hq⟩
  let M : S → ℂ →L[ℝ] ℂ := fun a => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a
  let N : ℝ → S → ℂ →L[ℝ] ℂ := fun t a => J t a
  -- the structures in the chart
  have hFM : ∀ t, ∀ a ∈ φ.source, ∀ w : ℂ, F (t, φ a) (M a w) = M a (N t a w) := by
    intro t a ha w
    have key : ∀ b, b = a → ∀ w : ℂ, M b (N t b w) = M a (N t a w) := by
      rintro b rfl w
      rfl
    refine (key _ (φ.left_inv ha) _).trans ?_
    exact congrArg (fun x : ℂ => M a (N t a x)) (mfderiv_symm_apply_mfderiv hφ ha w)
  have harea : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ φ.target, ∀ v : ℂ, v ≠ 0 →
      0 < CurveBootstrap.area v (F (t, y) v) := by
    intro t ht y hy v hv
    have ha := φ.map_target hy
    have hinj : Function.Injective (M (φ.symm y)) :=
      Function.LeftInverse.injective (mfderiv_symm_apply_mfderiv hφ ha)
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (M (φ.symm y) : ℂ →ₗ[ℝ] ℂ))).1 hinj v
    have h1 := hFM t _ ha w
    rw [φ.right_inv hy] at h1
    show 0 < CurveBootstrap.area (M (φ.symm y) w) (F (t, y) (M (φ.symm y) w))
    rw [h1, CurveBootstrap.area_planeDet]
    refine mul_pos (hdet _ ha) ?_
    have h2 := hpos t ht (φ.symm y) w fun h => hv (by rw [h, map_zero])
    have h3 : ∀ x y : ℂ, CurveBootstrap.area x y = (conj x * y).im := fun x y => by
      simp [CurveBootstrap.area, sub_eq_add_neg]
    rw [h3]
    exact h2
  set Q : (ℝ × ℂ) × ℂ → ℝ := fun q =>
    (Complex.normSq q.2 + Complex.normSq (F q.1 q.2)) / CurveBootstrap.area q.2 (F q.1 q.2)
  have hKc : IsCompact ((Icc (0 : ℝ) 1 ×ˢ K) ×ˢ Metric.sphere (0 : ℂ) 1) :=
    (isCompact_Icc.prod hK).prod (isCompact_sphere _ _)
  have hFc : ContinuousOn (fun q : (ℝ × ℂ) × ℂ => F q.1 q.2)
      ((Icc (0 : ℝ) 1 ×ˢ K) ×ˢ Metric.sphere (0 : ℂ) 1) :=
    (hF.comp continuousOn_fst fun q hq => ⟨hq.1.1, hKt hq.1.2⟩).clm_apply continuousOn_snd
  have hne : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ K) ×ˢ Metric.sphere (0 : ℂ) 1, q.2 ≠ 0 := fun q hq h => by
    have := hq.2
    rw [h] at this
    simp at this
  obtain ⟨C, hC⟩ := hKc.bddAbove_image (f := Q) (by
    refine ContinuousOn.div ?_ ?_ fun q hq =>
      (harea _ hq.1.1 _ (hKt hq.1.2) _ (hne q hq)).ne'
    · exact (Complex.continuous_normSq.comp_continuousOn continuousOn_snd).add
        (Complex.continuous_normSq.comp_continuousOn hFc)
    · exact ((Complex.continuous_re.comp_continuousOn continuousOn_snd).mul
        (Complex.continuous_im.comp_continuousOn hFc)).sub
        ((Complex.continuous_im.comp_continuousOn continuousOn_snd).mul
          (Complex.continuous_re.comp_continuousOn hFc)))
  refine ⟨(|C| + 1)⁻¹, by positivity, fun f t z ht hf heq hz hzK => ?_⟩
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  have hL : ∀ w : ℂ, fderiv ℝ (φ ∘ f) z w = M (f z) (df w) := fun w => by
    have h := mfderiv_comp z
      ((contMDiffAt_of_mem_maximalAtlas hφ hz).mdifferentiableAt (by simp)) hf
    rw [mfderiv_eq_fderiv] at h
    exact ContinuousLinearMap.ext_iff.1 h w
  set L := fderiv ℝ (φ ∘ f) z
  have hLI : L Complex.I = F (t, φ (f z)) (L 1) := by
    rw [hL, hL, hFM t _ hz]
    exact congrArg (M (f z)) heq
  have hd : CPT.planeDet L = CurveBootstrap.area (L 1) (L Complex.I) := rfl
  rw [hd, gradNorm, hLI]
  set v := L 1
  rcases eq_or_ne v 0 with h0 | h0
  · simp [h0, CurveBootstrap.area]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have h1 := hC (mem_image_of_mem Q (show ((t, φ (f z)), (‖v‖⁻¹ : ℝ) • v) ∈
    (Icc (0 : ℝ) 1 ×ˢ K) ×ˢ Metric.sphere (0 : ℂ) 1 from ⟨⟨ht, hzK⟩, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩))
  have ha := harea t ht _ (hKt hzK) v h0
  have h2 : (Complex.normSq v + Complex.normSq (F (t, φ (f z)) v)) /
      CurveBootstrap.area v (F (t, φ (f z)) v) ≤ C := by
    refine le_trans (le_of_eq ?_) h1
    simp only [Q, map_smul]
    have h3 : ∀ x : ℂ, Complex.normSq (‖v‖⁻¹ • x) = ‖v‖⁻¹ ^ 2 * Complex.normSq x := fun x => by
      rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    have h4 : ∀ x y : ℂ, CurveBootstrap.area (‖v‖⁻¹ • x) (‖v‖⁻¹ • y) =
        ‖v‖⁻¹ ^ 2 * CurveBootstrap.area x y := fun x y => by
      simp [CurveBootstrap.area]
      ring
    rw [h3, h3, h4, ← mul_add, mul_div_mul_left _ _ (by positivity)]
  rw [div_le_iff₀ ha] at h2
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) ha.le)

end BorderedFloer.Isotopy
