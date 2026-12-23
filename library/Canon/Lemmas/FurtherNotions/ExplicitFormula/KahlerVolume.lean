/-
The volume measure of the metric of a Kähler structure.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Manifold.EllipticPatch.Volume
import Canon.Lemmas.Manifold.LiouvilleExists
import Canon.Lemmas.MeasureTheory.ChartDetermined

/-!
# The volume of a Kähler manifold

The Riemannian volume measure of a multiple of the metric `Ω(·, J·)` of a Kähler structure is a
multiple of its Liouville measure, because a complex structure has determinant one.

## Main results

* `FurtherNotions.ExplicitFormula.det_eq_one`: the determinant of a complex structure.
* `FurtherNotions.ExplicitFormula.volumeMeasure_eq`: the volume measure.
-/

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.ExplicitFormula

section Determinant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A complex structure has determinant one. -/
theorem det_eq_one {J : E →ₗ[ℝ] E} (hJ : ∀ v, J (J v) = -v) : LinearMap.det J = 1 := by
  have h2 : J * J = (-1 : ℝ) • LinearMap.id := LinearMap.ext fun v => by
    simp [hJ]
  have h1 : (1 + J) * (1 + J) = (2 : ℝ) • J := by
    rw [add_mul, one_mul, mul_add, mul_one, h2, ← Module.End.one_eq_id]
    module
  have h3 := congrArg LinearMap.det h1
  have h4 := congrArg LinearMap.det h2
  rw [map_mul, LinearMap.det_smul] at h3 h4
  rw [LinearMap.det_id, mul_one] at h4
  have h5 : 0 ≤ LinearMap.det J := by
    have h6 : 0 ≤ (2 : ℝ) ^ finrank ℝ E * LinearMap.det J := h3 ▸ mul_self_nonneg _
    exact nonneg_of_mul_nonneg_right h6 (by positivity)
  rcases neg_one_pow_eq_or ℝ (finrank ℝ E) with h6 | h6 <;> rw [h6] at h4 <;> nlinarith

/-- The Gram determinants of a bilinear form and of its composition with a complex structure. -/
theorem det_gram_complexStructure {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {J : E →L[ℝ] E} (hJ : ∀ v, J (J v) = -v) (c : ℝ) :
    (Matrix.of fun i j => c * B (b i) (J (b j))).det =
      c ^ Fintype.card ι * (Matrix.of fun i j => B (b i) (b j)).det := by
  let B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := ContinuousLinearMap.toLinearMap₁₂ B
  have h1 := LinearMap.toMatrix₂_compl₂ b b b B₂ (J : E →ₗ[ℝ] E)
  have h2 : (Matrix.of fun i j => c * B (b i) (J (b j))) =
      c • (LinearMap.toMatrix₂ b b B₂ * LinearMap.toMatrix b b (J : E →ₗ[ℝ] E)) := by
    rw [← h1]
    ext i j
    simp [LinearMap.toMatrix₂_apply, B₂]
  have h3 : LinearMap.toMatrix₂ b b B₂ = Matrix.of fun i j => B (b i) (b j) := by
    ext i j
    simp [LinearMap.toMatrix₂_apply, B₂]
  rw [h2, Matrix.det_smul, Matrix.det_mul, LinearMap.det_toMatrix,
    det_eq_one (J := (J : E →ₗ[ℝ] E)) hJ, mul_one, h3]

omit [FiniteDimensional ℝ E] in
/-- The Gram determinants of a bilinear form on two orthonormal bases. -/
theorem det_gram_orthonormalBasis {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b : OrthonormalBasis ι ℝ E) (b' : OrthonormalBasis κ ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (Matrix.of fun i j => B (b i) (b j)).det = (Matrix.of fun i j => B (b' i) (b' j)).det := by
  let σ : κ ≃ ι := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b'.toBasis).symm.trans (finrank_eq_card_basis b.toBasis))
  let B₂ : LinearMap.BilinForm ℝ E := ContinuousLinearMap.toLinearMap₁₂ B
  have h1 := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b.toBasis (b'.reindex σ).toBasis B₂
  have h2 : ∀ b : OrthonormalBasis ι ℝ E, LinearMap.BilinForm.toMatrix b.toBasis B₂ =
      Matrix.of fun i j => B (b i) (b j) := fun b => by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, B₂]
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h2, h2, mul_right_comm] at h3
  have h4 : (b.toBasis.toMatrix (b'.reindex σ).toBasis).det *
      (b.toBasis.toMatrix (b'.reindex σ).toBasis).det = 1 := by
    have h5 := b.det_to_matrix_orthonormalBasis_real (b'.reindex σ)
    rw [Basis.det_apply] at h5
    rw [OrthonormalBasis.coe_toBasis]
    rcases h5 with h5 | h5 <;> rw [h5] <;> norm_num
  rw [h4, one_mul] at h3
  rw [h3, ← Matrix.det_submatrix_equiv_self σ]
  congr 1
  ext i j
  simp

end Determinant

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  (K : Manifold.KahlerStructure (𝓡 m) Ω)
  {γ : ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    (fun x : M => TangentSpace (𝓡 m) x)} {c : ℝ} (hc : 0 < c)
  (hγ : ∀ x X Y, γ.inner x X Y = c * Ω x X (K.J x Y))

include hc hγ

/-- The densities of the two measures in a chart. -/
theorem chartVolumeDensity_eq (x : M) {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ (extChartAt (𝓡 m) x).target) :
    Riemannian.chartVolumeDensity γ (chartAt (EuclideanSpace ℝ (Fin m)) x) y =
      ENNReal.ofReal √(c ^ m) * Manifold.liouvilleDensity Ω x y := by
  let E := EuclideanSpace ℝ (Fin m)
  let q := (extChartAt (𝓡 m) x).symm y
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) (𝓡 m) (extChartAt (𝓡 m) x).symm y
  let J : E →L[ℝ] E := K.J q
  let B : E →L[ℝ] E →L[ℝ] ℝ := Ω q
  have hA : A.IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 m) hy
    rwa [(𝓡 m).range_eq_univ, mfderivWithin_univ] at h
  have h1 : ∀ v, A (A.inverse v) = v := fun v => hA.self_apply_inverse v
  have h2 : ∀ v, A.inverse (A v) = v := fun v => hA.inverse_apply_self v
  let J' : E →L[ℝ] E := A.inverse.comp (J.comp A)
  have hJ' : ∀ v, J' (J' v) = -v := fun v => by
    change A.inverse (J (A (A.inverse (J (A v))))) = -v
    rw [h1, show J (J (A v)) = -A v from K.J_J q (A v), map_neg, h2]
  have h3 := det_gram_complexStructure (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (B.bilinearComp A A) hJ' c
  simp only [OrthonormalBasis.coe_toBasis] at h3
  rw [det_gram_orthonormalBasis (EuclideanSpace.basisFun (Fin m) ℝ) (stdOrthonormalBasis ℝ E),
    Fintype.card_fin] at h3
  have h4 : ∀ i j, Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric γ.inner
      (chartAt (EuclideanSpace ℝ (Fin m)) x) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = c * B.bilinearComp A A (EuclideanSpace.single i 1)
          (J' (EuclideanSpace.single j 1)) := fun i j =>
    (hγ q _ _).trans (congrArg (fun v => c * B (A (EuclideanSpace.single i 1)) v) (h1 _).symm)
  rw [Riemannian.chartVolumeDensity, Manifold.liouvilleDensity,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
  refine congrArg (fun t => ENNReal.ofReal √t) (Eq.trans ?_ h3)
  congr 1
  ext i j
  simpa using h4 i j

/-- **The volume measure** of the metric of a Kähler structure. -/
theorem volumeMeasure_eq [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (vol : Manifold.LiouvilleMeasure (𝓡 m) Ω) :
    Riemannian.volumeMeasure γ = ENNReal.ofReal √(c ^ m) • vol.μ := by
  refine Measure.ext_of_map_extChartAt (𝓡 m) fun x => ?_
  let e := chartAt (EuclideanSpace ℝ (Fin m)) x
  have hs : (extChartAt (𝓡 m) x).source = e.source := extChartAt_source (𝓡 m) x
  have ht := (isOpen_extChartAt_target (I := 𝓡 m) x).measurableSet
  have he := (continuousOn_extChartAt (I := 𝓡 m) x).aemeasurable (μ := Riemannian.volumeMeasure γ)
    (isOpen_extChartAt_source x).measurableSet
  rw [Measure.restrict_smul, Measure.map_smul, vol.map_chart]
  ext A hA
  have hB : MeasurableSet (e.source ∩ e ⁻¹' A) := by
    have h := e.open_source.measurableSet.subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 e.continuousOn).measurable hA)
    rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h
  have h1 : e '' (e.source ∩ e ⁻¹' A) = A ∩ (extChartAt (𝓡 m) x).target := by
    refine (e.toPartialEquiv.image_source_inter_eq' (e ⁻¹' A)).trans
      ((e.toPartialEquiv.target_inter_inv_preimage_preimage A).trans ?_)
    rw [inter_comm, extChartAt_target]
    simp [e]
  rw [Measure.map_apply_of_aemeasurable he hA,
    Measure.restrict_apply' (isOpen_extChartAt_source x).measurableSet, hs, inter_comm]
  refine (Riemannian.volumeMeasure_apply_of_subset_source (chart_mem_atlas _ x) hB
    inter_subset_left).trans ?_
  rw [h1, Measure.smul_apply, withDensity_apply _ hA, Measure.restrict_restrict hA, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (hA.inter ht) fun y hy => chartVolumeDensity_eq K hc hγ x hy.2

end FurtherNotions.ExplicitFormula

end
