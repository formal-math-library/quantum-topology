import Canon.Lemmas.Links.Proofs.HodgeTheory.AtlasForm
import Canon.Lemmas.Links.Proofs.HodgeTheory.MetricStar
import Canon.Lemmas.Riemannian.Global.Integral

/-!
# The star operator of a Riemannian metric

A Riemannian metric on a manifold with the charts of a `HodgeRiemann.ChartAtlas` has a star operator
on the global forms of the atlas. Its scalar product on global forms is the integral of the scalar
product of differential forms.

## Main definitions and results

* `Realization.metricInChart`: the metric in a chart.
* `Realization.hodgeStar`: the star operator of the metric.
* `Realization.hodgeSign_mul_top_mul`: the product of a form and the star of another one is their
  scalar product times the volume form.
* `Realization.hodgeSign_mul_integral`: the integrals of both sides.
-/

open Bundle HodgeRiemann Module MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace Published.Links.SquareIntegrableForm.Realization

variable {ι : Type} [Fintype ι] {d k : ℕ} {X : ChartAtlas ι d}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d * 2))) M]
  [IsManifold (𝓡 (d * 2)) ∞ M] (R : Realization X M)
  (g : ContMDiffRiemannianMetric (𝓡 (d * 2)) ∞ (EuclideanSpace ℝ (Fin (d * 2)))
    (fun x : M => TangentSpace (𝓡 (d * 2)) x))

/-- The metric read in the chart `σ`. -/
def metricInChart (σ : ι) (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  let B : EuclideanSpace ℝ (Fin (d * 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d * 2)) →L[ℝ] ℝ :=
    g.inner (R.point σ z)
  B.bilinearComp (R.frame σ z) (R.frame σ z)

theorem metricInChart_apply (σ : ι) (z u v : Fin d → ℂ) :
    R.metricInChart g σ z u v = g.inner (R.point σ z) (R.frame σ z u) (R.frame σ z v) :=
  rfl

theorem metricInChart_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) (u v : Fin d → ℂ) :
    R.metricInChart g τ (X.trans σ τ z) (fderiv ℝ (X.trans σ τ) z u) (fderiv ℝ (X.trans σ τ) z v) =
      R.metricInChart g σ z u v := by
  have h : ∀ x y : M, x = y → ∀ a b : EuclideanSpace ℝ (Fin (d * 2)),
      g.inner x a b = g.inner y a b := by
    rintro x _ rfl a b
    rfl
  rw [metricInChart_apply, metricInChart_apply, ← R.frame_trans hz]
  exact h _ _ (R.point_eq_point_iff.2 ⟨hz, rfl⟩).symm _ _

theorem chartMetric_real (σ : ι) (z u v : Fin d → ℂ) :
    chartMetric g.inner (R.chart σ) (real d z) (real d u) (real d v) =
      R.metricInChart g σ z u v := by
  have h1 : MDifferentiableAt (𝓡 (d * 2)) (𝓡 (d * 2)) (R.chart σ).symm (real d z) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 (d * 2)) (R.chart_mem σ)).mdifferentiableAt_symm
      (R.target_eq σ ▸ mem_univ _)
  have h2 := mfderiv_comp z h1 (real d).differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, (real d).fderiv] at h2
  have h3 : ∀ w, R.frame σ z w = mfderiv (𝓡 (d * 2)) (𝓡 (d * 2)) (R.chart σ).symm (real d z)
    (real d w) := fun w => DFunLike.congr_fun h2 w
  rw [metricInChart_apply, h3, h3]
  rfl

theorem contDiff_metricInChart (σ : ι) (u v : Fin d → ℂ) :
    ContDiff ℝ ∞ fun z => R.metricInChart g σ z u v := by
  have h := Riemannian.contDiffOn_chartMetric g (R.chart_mem σ)
  rw [R.target_eq σ, contDiffOn_univ] at h
  simp only [← chartMetric_real]
  exact ((h.comp (real d).contDiff).clm_apply contDiff_const).clm_apply contDiff_const

/-- The matrix of the metric in the chart `σ`. -/
def gram (σ : ι) (z : Fin d → ℂ) : Matrix (Coord d) (Coord d) ℝ :=
  LinearMap.toMatrix₂ (coordBasis d) (coordBasis d) (R.metricInChart g σ z).toLinearMap₁₂

theorem gram_apply (σ : ι) (z : Fin d → ℂ) (a b : Coord d) :
    R.gram g σ z a b = R.metricInChart g σ z (Form.coordVec a) (Form.coordVec b) := by
  rw [gram, LinearMap.toMatrix₂_apply, coordBasis_apply, coordBasis_apply]
  rfl

/-- In an orthonormal basis of the tangent space, the matrix of the metric is the identity and the
inner product of two forms is the sum of the products of their coefficients. -/
theorem exists_orthonormal (σ : ι) (z : Fin d → ℂ) : ∃ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
    (Form.coordMatrix A.toLinearMap)ᵀ * R.gram g σ z * Form.coordMatrix A.toLinearMap = 1 ∧
    ∀ (k : ℕ) (η θ : (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ),
      Published.Riemannian.formInner g η θ (R.point σ z) =
        ∑ S, Form.pullback A.toLinearMap (R.toGlobal η σ z) S *
          Form.pullback A.toLinearMap (R.toGlobal θ σ z) S := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 (d * 2)) x) :=
    ⟨g.toRiemannianMetric⟩
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 (d * 2)) (R.point σ z)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (d * 2))))
  have hn : finrank ℝ (TangentSpace (𝓡 (d * 2)) (R.point σ z)) = d * 2 := finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Coord d) ℝ (TangentSpace (𝓡 (d * 2)) (R.point σ z)) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d * 2)) (R.point σ z))).reindex
      ((finCongr hn).trans (coordIndex d))
  let A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := LinearMap.toContinuousLinearMap
    ((coordBasis d).constr ℝ fun a => R.coframe σ (R.point σ z) (e a))
  have hA : ∀ a, R.frame σ z (A (Form.coordVec a)) = e a := fun a => by
    rw [← coordBasis_apply]
    refine (congrArg (R.frame σ z) ((coordBasis d).constr_basis ℝ _ a)).trans ?_
    exact R.frame_coframe _ _ _
  refine ⟨A, ?_, fun k η θ => ?_⟩
  · rw [coordMatrix_eq, gram, ← LinearMap.toMatrix₂_compl₁₂]
    ext a b
    rw [LinearMap.toMatrix₂_apply, coordBasis_apply, coordBasis_apply, Matrix.one_apply,
      ← orthonormal_iff_ite.1 e.orthonormal a b]
    change g.inner (R.point σ z) (R.frame σ z (A (Form.coordVec a)))
      (R.frame σ z (A (Form.coordVec b))) = _
    rw [hA, hA]
    rfl
  · have h : ∀ (θ : (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ)
        (f : Fin k → Coord d), (R.inChart θ σ z).compContinuousLinearMap A (Form.coordVec ∘ f) =
          θ (R.point σ z) (e ∘ f) := fun θ f =>
      congrArg (θ (R.point σ z)) (funext fun i => hA (f i))
    simp only [toGlobal]
    rw [pullback_coeff, pullback_coeff, sum_coeff_mul_coeff, Published.Riemannian.formInner,
      sum_inner_comp_eq _ e]
    simp only [h, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
    exact mul_comm _ _

theorem det_gram_pos (σ : ι) (z : Fin d → ℂ) : 0 < (R.gram g σ z).det := by
  obtain ⟨A, hA, -⟩ := R.exists_orthonormal g σ z
  have h := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  by_contra! h0
  nlinarith [mul_self_nonneg (Form.coordMatrix A.toLinearMap).det]

theorem gram_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    (Form.coordMatrix (fderiv ℝ (X.trans σ τ) z).toLinearMap)ᵀ * R.gram g τ (X.trans σ τ z) *
      Form.coordMatrix (fderiv ℝ (X.trans σ τ) z).toLinearMap = R.gram g σ z := by
  rw [coordMatrix_eq, gram, ← LinearMap.toMatrix₂_compl₁₂]
  refine congrArg _ (LinearMap.ext fun u => LinearMap.ext fun v => ?_)
  exact R.metricInChart_trans g hz u v

/-- The product of a form and the star of another one is their inner product times the volume
form, which has the density `√(det g)` in a chart. -/
theorem hodgeSign_mul_top_mul (η θ : (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ)
    (σ : ι) (z : Fin d → ℂ) : hodgeSign k * Form.top d (R.toGlobal η σ z *
      metricStar (R.gram g σ z) (R.toGlobal θ σ z)) =
      √(R.gram g σ z).det * Published.Riemannian.formInner g η θ (R.point σ z) := by
  obtain ⟨A, hA, h⟩ := R.exists_orthonormal g σ z
  have hη : R.toGlobal η σ z ∈ Form.gr d k := coeff_mem_gr _
  rw [hodgeSign_mul_top_mul_metricStar hA hη, h]

include R in
theorem det_fderiv_trans_pos {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    0 < LinearMap.det (fderiv ℝ (X.trans σ τ) z).toLinearMap := by
  refine (X.det_fderiv_trans_nonneg hz).lt_of_ne' fun h0 => ?_
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  refine hv0 ?_
  rw [← R.coframe_frame σ z v, ← R.frame_trans hz]
  refine (congrArg _ (congrArg (R.frame τ _) (LinearMap.mem_ker.1 hv))).trans ?_
  rw [map_zero, map_zero]

/-- **The star operator of a Riemannian metric.** -/
def hodgeStar : HodgeStar X where
  star :=
    { toFun := fun f σ z => metricStar (R.gram g σ z) (f σ z)
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      map_smul' := fun r f => funext fun σ => funext fun z =>
        map_smul (metricStar (R.gram g σ z)) r (f σ z) }
  star_mem k a ha := by
    refine ⟨⟨fun σ => contDiff_metricStar (fun i j => ?_) (R.det_gram_pos g σ) (ha.1.1 σ),
      fun σ τ z hz => ?_⟩, fun σ z => metricStar_mem_gr _ (ha.2 σ z)⟩
    · simp only [gram_apply]
      exact R.contDiff_metricInChart g σ _ _
    · obtain ⟨A, hA, -⟩ := R.exists_orthonormal g τ (X.trans σ τ z)
      refine (pullback_metricStar hA (R.det_fderiv_trans_pos hz) _).trans ?_
      rw [R.gram_trans g hz, ha.1.2 σ τ z hz]
      rfl
  pairing_comm k a ha b hb := by
    refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (.of_forall fun z => ?_)
    obtain ⟨A, hA, -⟩ := R.exists_orthonormal g σ z
    refine congrArg (X.bump σ σ z * ·)
      (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hodgeSign_mul_self k)) ?_)
    refine (hodgeSign_mul_top_mul_metricStar hA (ha.2 σ z) _).trans
      (Eq.trans ?_ (hodgeSign_mul_top_mul_metricStar hA (hb.2 σ z) _).symm)
    simp only [mul_comm]
  pairing_nonneg k a ha := by
    rw [ChartAtlas.integral, Finset.mul_sum]
    refine Finset.sum_nonneg fun σ _ => ?_
    rw [← integral_const_mul]
    refine integral_nonneg fun z => ?_
    obtain ⟨A, hA, -⟩ := R.exists_orthonormal g σ z
    change 0 ≤ hodgeSign k * (X.bump σ σ z * Form.top d (a σ z * metricStar (R.gram g σ z) (a σ z)))
    rw [mul_left_comm, hodgeSign_mul_top_mul_metricStar hA (ha.2 σ z)]
    exact mul_nonneg (X.bump_nonneg σ σ z) (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun S _ => mul_self_nonneg _))

theorem volDensity_chartMetric (σ : ι) (z : Fin d → ℂ) :
    Riemannian.Coord.volDensity (chartMetric g.inner (R.chart σ)) (real d z) =
      √(R.gram g σ z).det := by
  rw [Riemannian.Coord.volDensity, ← Matrix.det_submatrix_equiv_self (coordIndex d)]
  congr 2
  ext i j
  rw [Matrix.submatrix_apply, gram_apply, ← chartMetric_real, real_coordVec, real_coordVec]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The integral over the manifold as a sum over the charts. -/
theorem integral_eq_sum {f : M → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(Riemannian.volumeMeasure g) =
      ∑ σ, ∫ z, X.bump σ σ z * (√(R.gram g σ z).det * f (R.point σ z)) := by
  have h1 : ∀ σ, Continuous fun x => R.bump σ x * f x := fun σ => (R.continuous_bump σ).mul hf
  have h2 : ∫ x, f x ∂(Riemannian.volumeMeasure g) =
      ∑ σ, ∫ x, R.bump σ x * f x ∂(Riemannian.volumeMeasure g) := by
    rw [← integral_finsetSum _ fun σ _ => Riemannian.Global.integrable_of_continuous g (h1 σ)]
    simp only [← Finset.sum_mul, R.sum_bump, one_mul]
  rw [h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Riemannian.Global.integral_eq_setIntegral_chart g (R.chart_mem σ) (h1 σ) fun x hx =>
    R.mem_source_of_bump_ne_zero (left_ne_zero_of_mul hx), R.target_eq σ, setIntegral_univ,
    ← measurePreserving_real.integral_comp (real d).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change Riemannian.Coord.volDensity (chartMetric g.inner (R.chart σ)) (real d z) *
    (R.bump σ (R.point σ z) * f (R.point σ z)) = _
  rw [R.volDensity_chartMetric, R.bump_point, mul_left_comm]

/-- The scalar products of the two spaces of smooth forms agree. -/
theorem hodgeSign_mul_integral (η θ : Published.Riemannian.smoothForms (n := d * 2) (M := M) ℝ k) :
    hodgeSign k * X.integral (R.toGlobal η.1 * (R.hodgeStar g).star (R.toGlobal θ.1)) =
      ∫ x, Published.Riemannian.formInner g η.1 θ.1 x ∂(Riemannian.volumeMeasure g) := by
  rw [R.integral_eq_sum g (Published.Riemannian.continuous_formInner η.2 θ.2), ChartAtlas.integral,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact (mul_left_comm _ _ _).trans
    (congrArg (X.bump σ σ z * ·) (R.hodgeSign_mul_top_mul g η.1 θ.1 σ z))

end Published.Links.SquareIntegrableForm.Realization
