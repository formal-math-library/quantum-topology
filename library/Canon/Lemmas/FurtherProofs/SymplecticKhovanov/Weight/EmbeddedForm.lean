/-
The form that an embedding in a real inner product space gives on a complex manifold.
-/
import Canon.Lemmas.FloerAnalysis.TR.GaugeFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.KahlerForm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OpenExtension

/-!
# Taming forms from embeddings

An immersion of a complex manifold in a real inner product space gives a smooth form that tames
multiplication by `i`.  Where the immersion is complex linear and isometric in a Hermitian space,
this form is the Kähler form.

## Main definitions and results

* `SeidelSmith.embeddedForm e`: the form.
* `SeidelSmith.isTamingForm_embeddedForm`, `SeidelSmith.isSmoothForm_embeddedForm`: it tames
  multiplication by `i`, and it is smooth.
* `SeidelSmith.embeddedForm_eq_kahlerForm`: comparison with the Kähler form.
-/

open Set HeegaardFloer FloerAnalysis EmbeddedKahler
open FloerAnalysis.Orientation (IsTamingForm)
open HeegaardFloer.PathCoefficients (coefficients)
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : X → W}

/-- The derivative of a map to a vector space, as a map of vector spaces. -/
def realDifferential (e : X → W) (x : X) : (Fin d → ℂ) →L[ℝ] W :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x

/-- The antisymmetric part of the inner product of the derivative of `e` on `i v` and on `w`. -/
def embeddedForm (e : X → W) (x : X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  let B : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
  (1 / 2 : ℝ) •
    (B.bilinearComp ((realDifferential e x).comp (Gauge.mulI d)) (realDifferential e x) -
      B.bilinearComp (realDifferential e x) ((realDifferential e x).comp (Gauge.mulI d)))

theorem embeddedForm_apply (e : X → W) (x : X) (v w : Fin d → ℂ) :
    embeddedForm e x v w = (⟪realDifferential e x (Complex.I • v), realDifferential e x w⟫_ℝ -
      ⟪realDifferential e x v, realDifferential e x (Complex.I • w)⟫_ℝ) / 2 := by
  change (1 / 2 : ℝ) * (⟪realDifferential e x (Complex.I • v), realDifferential e x w⟫_ℝ -
    ⟪realDifferential e x v, realDifferential e x (Complex.I • w)⟫_ℝ) = _
  ring

/-- The form of an immersion tames multiplication by `i`. -/
theorem isTamingForm_embeddedForm {x : X}
    (he : Function.Injective (realDifferential (d := d) e x)) :
    IsTamingForm (embeddedForm (d := d) e x) := by
  have hI : ∀ v : Fin d → ℂ, Complex.I • Complex.I • v = -v := fun v => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  refine ⟨fun v w => ?_, fun v w => ?_, fun v hv => ?_⟩
  · rw [embeddedForm_apply, embeddedForm_apply, real_inner_comm (realDifferential e x w),
      real_inner_comm (realDifferential e x (Complex.I • w))]
    ring
  · rw [embeddedForm_apply, embeddedForm_apply, hI, hI, map_neg, map_neg, inner_neg_left,
      inner_neg_right]
    ring
  · rw [embeddedForm_apply, hI, map_neg, inner_neg_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    have h1 : 0 < ‖realDifferential e x v‖ := norm_pos_iff.2 fun h =>
      hv (he (h.trans (map_zero _).symm))
    nlinarith [sq_nonneg ‖realDifferential e x (Complex.I • v)‖, pow_pos h1 2]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The coefficients of a path in a chart, carried to the tangent spaces. -/
theorem flatDeriv_coefficients (A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (s : ℝ) (x₀ : X)
    {y : Fin d → ℂ} (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) (v : Fin d → ℂ) :
    GLUB.flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y (coefficients A x₀ (s, y) v) =
      GLUB.flatPath A s ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
        (GLUB.flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v) := by
  obtain ⟨u, hu, hA⟩ := exists_unit_coefficients (X := X) x₀ (p := (s, y)) hy
  rw [show GLUB.flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y = (u⁻¹).1 from hu, hA, mul_assoc]
  exact DFunLike.congr_fun (u.inv_mul_cancel_left _) v

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A form in a chart, on vectors read there. -/
theorem formInChart_apply (Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (x₀ : X)
    (y v w : Fin d → ℂ) : formInChart Ω x₀ y v w =
      Ω ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
        (GLUB.flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v)
        (GLUB.flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y w) :=
  rfl

/-- **The form of an immersion is smooth.** -/
theorem isSmoothForm_embeddedForm
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hinj : ∀ x, Function.Injective (realDifferential (d := d) e x)) :
    IsSmoothForm (embeddedForm (d := d) e) := by
  refine ⟨fun x => (isTamingForm_embeddedForm (hinj x)).skew, fun x v h => by_contra fun hv =>
    ((isTamingForm_embeddedForm (hinj x)).pos v hv).ne' (h _), fun x₀ => ?_⟩
  have hs := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) x₀
  have h1 : ContDiffOn ℝ ∞ (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := (he.comp_contMDiffOn hs).contDiffOn
  have h2 := h1.fderiv_of_isOpen (m := ∞) (isOpen_extChartAt_target x₀) (by simp)
  have h3 : ContDiffOn ℝ ∞ (fun y => coefficients (complexStructurePath (d := d) X) x₀ (0, y))
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target :=
    ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hI).2 x₀).comp
      (contDiff_prodMk_right 0).contDiffOn fun y hy => ⟨by simp, hy⟩
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  have hc : ∀ v : Fin d → ℂ, ContDiffOn ℝ ∞ (fun _ : Fin d → ℂ => v)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := fun v => contDiffOn_const
  refine ((((h2.clm_apply (h3.clm_apply (hc v))).inner ℝ (h2.clm_apply (hc w))).sub
    ((h2.clm_apply (hc v)).inner ℝ (h2.clm_apply (h3.clm_apply (hc w))))).div_const 2).congr
      fun y hy => ?_
  have h4 : ∀ v : Fin d → ℂ, fderiv ℝ (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) y v =
      realDifferential e ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
        (GLUB.flatDeriv (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y v) := fun v => by
    have h := mfderiv_comp y ((he _).mdifferentiableAt (by simp))
      ((hs.contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h v
  rw [h4, h4, h4, h4, flatDeriv_coefficients _ _ _ hy, flatDeriv_coefficients _ _ _ hy]
  rw [formInChart_apply, embeddedForm_apply]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **Comparison.**  Where the immersion is, up to a constant and an isometry, an embedding as a
Kähler submanifold, the form is the Kähler form. -/
theorem embeddedForm_eq_kahlerForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
    {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι) {j : M → X}
    (hj : Manifold.IsChartExtension (Fin d → ℂ) j) {x : M}
    (he : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e (j x)) (L : E →ₗᵢ[ℝ] W) (c : W)
    (h : ∀ᶠ y in 𝓝 x, e (j y) = c + L (ι y)) :
    embeddedForm (d := d) e (j x) = kahlerForm (d := d) ι x := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hd (v : Fin d → ℂ) : realDifferential e (j x) v = L (differentialAt (d := d) ι x v) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) (fun y => c + L (ι y)) x
        (L.toContinuousLinearMap.comp (differentialAt (d := d) ι x)) :=
      (L.toContinuousLinearMap.hasFDerivAt.const_add c).hasMFDerivAt.comp x
        ((hι.1.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (DFunLike.congr_fun (hj.mfderiv_comp he) v).symm.trans
      (DFunLike.congr_fun (h1.congr_of_eventuallyEq h).mfderiv v)
  have hin (a b : E) : ⟪Complex.I • a, b⟫_ℝ = (⟪a, b⟫_ℂ).im := by
    change (⟪Complex.I • a, b⟫_ℂ).re = _
    rw [inner_smul_left]
    simp
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h1 := (isTamingForm_kahlerForm hι x).skew w v
  change (⟪differentialAt (d := d) ι x w, differentialAt (d := d) ι x v⟫_ℂ).im =
    -(⟪differentialAt (d := d) ι x v, differentialAt (d := d) ι x w⟫_ℂ).im at h1
  rw [embeddedForm_apply, hd, hd, hd, hd, L.inner_map_map, L.inner_map_map, hι.2.2, hι.2.2, hin,
    real_inner_comm, hin, h1, sub_neg_eq_add, add_self_div_two]
  rfl

end SeidelSmith
