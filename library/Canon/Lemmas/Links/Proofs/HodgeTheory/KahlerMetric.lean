import Canon.Lemmas.Links.Proofs.HodgeTheory.MetricHodgeStar
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerHodgeStar
import Canon.Lemmas.Riemannian.Geometrisation.LimitMetric

/-!
# The metric of a Kähler form

A Kähler form `w` on an atlas gives the scalar products `w (u, i v)` in its charts. They are those
of a Riemannian metric on the manifold, and the star operator of the Kähler form is that of this
metric.

## Main definitions and results

* `kahlerBilin w`: the bilinear form `w (u, i v)`.
* `eq_metricStar`: the star operators at a point.
* `exists_metric`: the Kähler metric.
* `hodgeStar_eq`: the star operators on global forms.
-/

open Bundle HodgeRiemann Module Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Published.Links.SquareIntegrableForm

variable {d : ℕ}

/-- The bilinear form `w (u, i v)` of a form `w` of degree two. -/
def kahlerBilin (w : Form d) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ :=
  (Form.bilin w).compl₂ ((Complex.I • LinearMap.id : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).restrictScalars ℝ)

theorem kahlerBilin_apply (w : Form d) (u v : Fin d → ℂ) :
    kahlerBilin w u v = Form.bilin w u (Complex.I • v) :=
  rfl

theorem kahlerBilin_pullback (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) {w : Form d}
    (hw : w ∈ Form.gr d 2) (u v : Fin d → ℂ) :
    kahlerBilin (Form.pullback (L.restrictScalars ℝ) w) u v = kahlerBilin w (L u) (L v) := by
  rw [kahlerBilin_apply, Form.bilin_pullback _ hw, kahlerBilin_apply, ← map_smul]
  rfl

theorem kahlerBilin_standardForm (u v : Fin d → ℂ) :
    kahlerBilin (Form.standardForm d) u v = ∑ a, Form.coordFun a u * Form.coordFun a v := by
  rw [kahlerBilin_apply, Form.standardForm, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
    ← (toLex : Fin d × Fin 2 ≃ Coord d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Form.bilin_coordForm_mul, Fin.sum_univ_two]
  simp [Form.coordFun]

/-- The star of a form of degree two at a point is that of the metric `w (u, i v)`. -/
theorem eq_metricStar {w : Form d} {st : Form d →ₗ[ℝ] Form d} (h : Form.IsStarAt w st)
    (hw : w ∈ Form.gr d 2) :
    st = metricStar (LinearMap.toMatrix₂ (coordBasis d) (coordBasis d) (kahlerBilin w)) := by
  obtain ⟨e, he, hst⟩ := h
  set G := LinearMap.toMatrix₂ (coordBasis d) (coordBasis d) (kahlerBilin w)
  set L := e.toLinearMap.restrictScalars ℝ
  have hG : (Form.coordMatrix L)ᵀ * G * Form.coordMatrix L = 1 := by
    rw [coordMatrix_eq, ← LinearMap.toMatrix₂_compl₁₂]
    ext a b
    rw [LinearMap.toMatrix₂_apply, coordBasis_apply, coordBasis_apply, Matrix.one_apply]
    change kahlerBilin w (e (Form.coordVec a)) (e (Form.coordVec b)) = _
    refine (kahlerBilin_pullback e.toLinearMap hw _ _).symm.trans ?_
    rw [he, kahlerBilin_standardForm]
    simp [Form.coordFun_coordVec, eq_comm]
  have hdet : 0 < LinearMap.det L := by
    refine (Complex.normSq_pos.2 e.isUnit_det'.ne_zero).trans_eq ?_
    exact (Form.det_restrictScalars_complex _).symm
  refine LinearMap.ext fun f => Form.pullback_injective e ?_
  rw [hst, pullback_metricStar hG hdet, hG, metricStar_one]

section Metric

variable {ι : Type} [Fintype ι] {X : ChartAtlas ι d} {w : ι → (Fin d → ℂ) → Form d}

theorem kahlerBilin_trans (hw : X.IsKahler w) {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ)
    (u v : Fin d → ℂ) : kahlerBilin (w τ (X.trans σ τ z)) (fderiv ℝ (X.trans σ τ) z u)
      (fderiv ℝ (X.trans σ τ) z v) = kahlerBilin (w σ z) u v := by
  rw [← hw.isGlobal.2 σ τ z hz, X.fderiv_trans hz]
  exact (kahlerBilin_pullback (fderiv ℂ (X.trans σ τ) z).toLinearMap (hw.mem_gr τ _) u v).symm

theorem kahlerBilin_symm (hw : X.IsKahler w) (σ : ι) (z u v : Fin d → ℂ) :
    kahlerBilin (w σ z) u v = kahlerBilin (w σ z) v u := by
  have h : kahlerBilin (w σ z) u v =
      Form.bilin (w σ z) (Complex.I • u) (Complex.I • Complex.I • v) := by
    conv_lhs => rw [kahlerBilin_apply, ← hw.invariant σ z, Form.J,
      Form.bilin_pullback _ (hw.mem_gr σ z)]
    rfl
  rw [h, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, ← Form.bilin_antisymm]
  rfl

theorem kahlerBilin_pos (hw : X.IsKahler w) (σ : ι) (z : Fin d → ℂ) {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < kahlerBilin (w σ z) v v := by
  have h := hw.positive σ z v hv
  set g := (LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ with hg
  have huniv : (Finset.univ : Finset (Coord 1)) = {toLex (0, 0), toLex (0, 1)} := by decide
  have hlt : (toLex (0, 0) : Coord 1) < toLex (0, 1) := by decide
  have htop : Form.top 1 (Form.pullback g (w σ z)) = Form.bilin (Form.pullback g (w σ z))
      (Form.coordVec (toLex (0, 0))) (Form.coordVec (toLex (0, 1))) := by
    rw [Form.bilin_coordVec _ hlt, ← huniv]
    rfl
  rw [htop, Form.bilin_pullback g (hw.mem_gr σ z)] at h
  simpa [hg, Form.coordVec, kahlerBilin_apply] using h

theorem contDiff_kahlerBilin (hw : X.IsKahler w) (σ : ι) (u v : Fin d → ℂ) :
    ContDiff ℝ ∞ fun z => kahlerBilin (w σ z) u v :=
  (LinearMap.toContinuousLinearMap (((LinearMap.applyₗ (Complex.I • v)).comp
    (LinearMap.applyₗ u)).comp Form.bilin)).contDiff.comp (hw.isGlobal.1 σ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d * 2))) M]
  [IsManifold (𝓡 (d * 2)) ∞ M] (R : Realization X M)

/-- **The Kähler metric**: in the charts it is `w (u, i v)`. -/
theorem exists_metric (hw : X.IsKahler w) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 (d * 2)) ∞ (EuclideanSpace ℝ (Fin (d * 2)))
      (fun x : M => TangentSpace (𝓡 (d * 2)) x),
      ∀ σ z u v, R.metricInChart g σ z u v = kahlerBilin (w σ z) u v := by
  let E := EuclideanSpace ℝ (Fin (d * 2))
  let G : ι → E → E →L[ℝ] E →L[ℝ] ℝ := fun σ y => LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ
      (kahlerBilin (w σ ((real d).symm y))).compl₁₂ (real d).symm.toLinearMap
        (real d).symm.toLinearMap)
  have hG : ∀ σ y u v, G σ y u v =
      kahlerBilin (w σ ((real d).symm y)) ((real d).symm u) ((real d).symm v) :=
    fun _ _ _ _ => rfl
  have hs : ∀ σ, (R.chart σ).symm.source = univ := R.target_eq
  have hm : ∀ σ, Riemannian.IsMetricOn (G σ) (R.chart σ).symm.source := fun σ => by
    rw [hs]
    refine ⟨isOpen_univ, ?_, fun y u v => kahlerBilin_symm hw σ _ _ _, fun y _ u hu =>
      kahlerBilin_pos hw σ _ fun h => hu ?_⟩
    · refine contDiffOn_univ.2 (contDiff_iff_contDiffAt.2 fun y =>
        Riemannian.contDiffAt_clm_apply fun u => Riemannian.contDiffAt_clm_apply fun v => ?_)
      exact ((contDiff_kahlerBilin hw σ _ _).comp (real d).symm.contDiff).contDiffAt
    · simpa using congrArg (real d) h
  have hc : ∀ σ τ, ∀ y ∈ (R.chart σ).symm.source, (R.chart σ).symm y ∈ (R.chart τ).symm.target →
      Riemannian.PullsBackNear (G σ) (G τ) ((R.chart τ).symm.symm ∘ (R.chart σ).symm) y := by
    intro σ τ y _ hy
    obtain ⟨z, rfl⟩ := (real d).surjective y
    obtain ⟨w', hw'⟩ : ∃ w', R.point τ w' = R.point σ z := ⟨_, R.point_symm_chart hy⟩
    have hz : z ∈ X.dom σ τ := (R.point_eq_point_iff.1 hw'.symm).1
    have hev : ∀ y ∈ (real d).symm ⁻¹' X.dom σ τ, ((R.chart τ).symm.symm ∘ (R.chart σ).symm) y =
        real d (X.trans σ τ ((real d).symm y)) := fun y hy => by
      obtain ⟨z, rfl⟩ := (real d).surjective y
      rw [mem_preimage, (real d).symm_apply_apply] at hy
      rw [(real d).symm_apply_apply, ← R.chart_point τ (X.trans σ τ z),
        ← R.point_eq_point_iff.2 ⟨hy, rfl⟩]
      rfl
    have hO : IsOpen ((real d).symm ⁻¹' X.dom σ τ) :=
      (X.isOpen_dom σ τ).preimage (real d).symm.continuous
    have hzO : real d z ∈ (real d).symm ⁻¹' X.dom σ τ := by
      rwa [mem_preimage, (real d).symm_apply_apply]
    filter_upwards [hO.mem_nhds hzO] with y hy u v
    have hd : HasFDerivAt ((R.chart τ).symm.symm ∘ (R.chart σ).symm)
        ((real d).toContinuousLinearMap ∘L fderiv ℝ (X.trans σ τ) ((real d).symm y) ∘L
          (real d).symm.toContinuousLinearMap) y := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem (hO.mem_nhds hy) hev)
      exact (real d).hasFDerivAt.comp y ((((X.contDiffAt_trans hy).differentiableAt
        (by simp)).hasFDerivAt).comp y (real d).symm.hasFDerivAt)
    rw [hd.fderiv, hev y hy, hG, hG, ← kahlerBilin_trans hw hy]
    simp
  obtain ⟨g, hg⟩ := Riemannian.exists_metric_of_charts (P := fun σ => (R.chart σ).symm)
    (fun σ => by simpa using R.chart_mem σ) (eq_univ_of_forall fun x => mem_iUnion.2
      (R.exists_mem_source x)) G hm hc
  refine ⟨g, fun σ z u v => ?_⟩
  rw [← R.chartMetric_real]
  refine (congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B (real d u) (real d v))
    (hg σ (real d z) (hs σ ▸ mem_univ _))).trans ?_
  rw [hG]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- The star operator of a Kähler form is that of its metric. -/
theorem hodgeStar_eq (hw : X.IsKahler w)
    {g : ContMDiffRiemannianMetric (𝓡 (d * 2)) ∞ (EuclideanSpace ℝ (Fin (d * 2)))
      (fun x : M => TangentSpace (𝓡 (d * 2)) x)}
    (hg : ∀ σ z u v, R.metricInChart g σ z u v = kahlerBilin (w σ z) u v) :
    R.hodgeStar g = hw.starField.toHodgeStar := by
  have hext : ∀ S T : HodgeStar X, S.star = T.star → S = T := by
    rintro ⟨S, _, _, _⟩ ⟨T, _, _, _⟩ rfl
    rfl
  refine hext _ _ (LinearMap.ext fun f => funext fun σ => funext fun z => ?_)
  change metricStar (R.gram g σ z) (f σ z) = Form.star (w σ z) (f σ z)
  rw [eq_metricStar (hw.isStarAt σ z) (hw.mem_gr σ z), Realization.gram]
  congr 3
  exact LinearMap.ext₂ (hg σ z)

end Metric

end Published.Links.SquareIntegrableForm
