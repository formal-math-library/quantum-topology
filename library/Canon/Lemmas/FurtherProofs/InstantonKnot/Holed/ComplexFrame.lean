/-
Riemannian metrics on Riemann surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfMetric

/-!
# Riemannian metrics on Riemann surfaces

The tangent spaces of a Riemann surface are complex lines, so they are oriented.  Each Riemann
surface has a Riemannian metric with positive orthonormal frames.

## Main definition

* `FurtherProofs.InstantonKnot.pairArea`: the oriented area of a parallelogram.

## Main results

* `FurtherProofs.InstantonKnot.exists_hasMFDerivAt_smul`: the derivative of a holomorphic map.
* `FurtherProofs.InstantonKnot.exists_metricFrame_pairArea_pos`: the metric.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The area of the parallelogram of two vectors of the plane. -/
def pairArea (v : Fin 2 → ℂ) : ℝ := (v 0).re * (v 1).im - (v 0).im * (v 1).re

theorem pairArea_mul (v : Fin 2 → ℂ) (z : ℂ) :
    pairArea (fun i => z * v i) = pairArea v * Complex.normSq z := by
  simp only [pairArea, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem pairArea_sum (B : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℂ) :
    pairArea (fun i => ∑ l, B i l • v l) = B.det * pairArea v := by
  simp only [pairArea, Fin.sum_univ_two, Matrix.det_fin_two, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

theorem exists_matrix_of_pairArea_pos {v w : Fin 2 → ℂ} (hv : 0 < pairArea v)
    (hw : 0 < pairArea w) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, 0 < B.det ∧ ∀ i, v i = ∑ l, B i l • w l := by
  have h (i : Fin 2) : v i = ∑ l, (Matrix.of fun i => ![pairArea ![v i, w 1] / pairArea w,
      pairArea ![w 0, v i] / pairArea w]) i l • w l := by
    have h0 := hw.ne'
    simp only [Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      field_simp
      simp only [pairArea, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      field_simp
      simp only [pairArea, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  refine ⟨_, ?_, h⟩
  rw [funext h, pairArea_sum] at hv
  exact pos_of_mul_pos_left hv hw.le

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- Holomorphic maps are smooth. -/
theorem contMDiffOn_real {f : X → Y} {s : Set X} (h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f s) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s :=
  fun x hx => ⟨(h x hx).1, ((h x hx).2.restrict_scalars ℝ).of_le le_top⟩

theorem isLocalDiffeomorphAt_real {e : OpenPartialHomeomorph X Y}
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (he' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    {x : X} (hx : x ∈ e.source) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e x :=
  isLocalDiffeomorphAt_of_symm_contMDiffOn e (contMDiffOn_real he) (contMDiffOn_real he') hx

/-- The real derivative of a holomorphic map of surfaces is multiplication by a number. -/
theorem exists_hasMFDerivAt_smul {f : X → Y} {x : X} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    ∃ z : ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (z • ContinuousLinearMap.id ℝ ℂ) := by
  let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
  refine ⟨D 1, hf.hasMFDerivAt.1, (HasFDerivWithinAt.restrictScalars ℝ
    hf.hasMFDerivAt.2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)⟩
  exact (congrArg D (mul_one v)).symm.trans ((D.map_smul v 1).trans (mul_comm v (D 1)))

/-- **Riemann surfaces have metrics with positive frames.** -/
theorem exists_metricFrame_pairArea_pos (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [SigmaCompactSpace X] :
    ∃ T : MetricFrame 𝓘(ℝ, ℂ) X 2, ∀ x, 0 < pairArea fun i => T.frame i x := by
  let e (k : X) (i : Fin 2) (x : X) : TangentSpace 𝓘(ℝ, ℂ) x :=
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) k).localFrame Complex.basisOneI i x
  have he (k : X) : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ (e k) (chartAt ℂ k).source :=
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) k).isLocalFrameOn_localFrame_baseSet _ _ _
  have hpos (k : X) {x : X} (hx : x ∈ (chartAt ℂ k).source) : 0 < pairArea fun i => e k i x := by
    obtain ⟨z, hz⟩ := exists_hasMFDerivAt_smul (f := extChartAt 𝓘(ℝ, ℂ) k)
      (mdifferentiableAt_extChartAt (I := 𝓘(ℂ)) hx)
    let v (i : Fin 2) : ℂ := e k i x
    have h1 : (fun i => z * v i) = Complex.basisOneI := funext fun i => by
      refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L (v i)) hz.mfderiv).symm.trans
        ((congrArg (fun L : ℂ →L[ℝ] ℂ => L (v i))
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, ℂ)) hx)).symm.trans ?_)
      let t := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) k
      refine (congrFun (t.coe_linearMapAt_of_mem (R := ℝ) hx) _).trans ?_
      refine Eq.trans ?_ ((t.linearEquivAt ℝ x hx).apply_symm_apply (Complex.basisOneI i))
      exact congrArg (t.linearEquivAt ℝ x hx) (t.localFrame_apply_of_mem_baseSet _ hx)
    have h2 := pairArea_mul v z
    rw [h1] at h2
    refine pos_of_mul_pos_left (h2 ▸ ?_) (Complex.normSq_nonneg z)
    simp [pairArea]
  obtain ⟨s, hsc, hsX⟩ := countable_cover_nhds_of_sigmaCompact fun x : X =>
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  let C : PositiveCover 𝓘(ℝ, ℂ) X 2 :=
    { Index := s
      countable_index := hsc.to_subtype
      source := fun k => (chartAt ℂ (k : X)).source
      isOpen_source := fun k => (chartAt ℂ (k : X)).open_source
      exists_mem_source := fun x => by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hsX.ge (mem_univ x))
        exact ⟨⟨y, hy⟩, hxy⟩
      frame := fun k => e k
      isLocalFrameOn := fun k => he k
      exists_change := fun k l x hk hl => exists_matrix_of_pairArea_pos (hpos k hk) (hpos l hl) }
  obtain ⟨g, -⟩ := C.exists_metric (A := ∅) (by simp) (K := ∅) isClosed_empty (by simp)
  refine ⟨(C.toFrameCover g).toMetricFrame, fun x => ?_⟩
  have hk := (C.toFrameCover g).mem_source_first x
  exact (pairArea_sum _ _).symm ▸ mul_pos (g.posDef_root hk).det_pos (hpos _ hk)

end FurtherProofs.InstantonKnot
