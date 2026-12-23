/-
The parts of the stretched operator as symmetric operators, and the sections of constants.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Regular
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd.Direction

/-!
# Symmetric parts and constant sections

If one stretched metric besides the metric itself is given, the fibre, horizontal and curvature
parts are symmetric, so the first two are orthogonal on every section. A value `c` gives the
sections `(η c, 0)` and `(0, ⋆c)`; the curvature part pairs the first with itself by the integral of
the curvature.

## Main results

* `Gauge.FibreData.inner_fibreOp_horizontalOp`: the orthogonality.
* `Gauge.FibreData.sectionInner_curvatureOp_vertical`: the integral of the curvature.
-/

open Module Set MeasureTheory
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.FibreData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} (D : FibreData g o)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The metric is its own stretching by one. -/
theorem isStretched_one : D.IsStretched g 1 := fun x v w => by simp

variable (M) in
/-- A value as a constant function. -/
def constantForm : W →ₗ[ℝ] valuedForms (𝓡 3) M W 0 where
  toFun c := ⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c,
    (Manifold.isSmoothForm_constOfIsEmpty_iff fun _ : M => c).2 contMDiff_const⟩
  map_add' c c' := by
    ext x v
    rfl
  map_smul' r c := by
    ext x v
    rfl

/-- The values of a constant function. -/
theorem constantForm_apply (c : W) (x : M) (v : Fin 0 → TangentSpace (𝓡 3) x) :
    (constantForm M c).1 x v = c :=
  rfl

/-- A constant is parallel if the coefficient form kills it. -/
theorem twistedExtDeriv_constantForm
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)} {c : W}
    (h : ∀ x v, Φ x v c = 0) : twistedExtDeriv Φ (constantForm M c).1 = 0 :=
  oneForm_ext fun x u => by
    rw [twistedExtDeriv_apply_vec1, constantForm_apply, h, add_zero,
      show Manifold.extDeriv (𝓡 3) (constantForm M c).1 = 0 from
        Manifold.extDeriv_constOfIsEmpty_const c]

variable [FiniteDimensional ℝ W]
  {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)

/-- The section `(η c, 0)`. -/
def verticalSection : W →ₗ[ℝ] (pairCharts g o W).SmoothSection :=
  (pairEquiv g o W).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ
    (D.circleCalculus hF hΦ).wedge 0 ∘ₗ constantForm M

/-- The section `(0, ⋆c)`. -/
def topSection : W →ₗ[ℝ] (pairCharts g o W).SmoothSection :=
  (pairEquiv g o W).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ
    (D.circleCalculus hF hΦ).star 0 3 ∘ₗ constantForm M

/-- The vertical sections as pairs. -/
theorem pairEquiv_verticalSection (c : W) :
    pairEquiv g o W (D.verticalSection hF hΦ c) =
      ((D.circleCalculus hF hΦ).wedge 0 (constantForm M c), 0) :=
  (pairEquiv g o W).apply_symm_apply _

/-- The top sections as pairs. -/
theorem pairEquiv_topSection (c : W) :
    pairEquiv g o W (D.topSection hF hΦ c) =
      (0, (D.circleCalculus hF hΦ).star 0 3 (constantForm M c)) :=
  (pairEquiv g o W).apply_symm_apply _

/-- Constants give different vertical sections. -/
theorem injective_verticalSection [Nonempty M] :
    Function.Injective (D.verticalSection hF hΦ) := fun c c' h => by
  have e := congrArg (fun p => (D.circleCalculus hF hΦ).contract 0 (pairEquiv g o W p).1) h
  simp only [pairEquiv_verticalSection, CircleCalculus.contract_wedge_zero] at e
  obtain ⟨x⟩ := ‹Nonempty M›
  exact congrArg (fun a : valuedForms (𝓡 3) M W 0 => a.1 x ![]) e

/-- Constants give different top sections. -/
theorem injective_topSection [Nonempty M] : Function.Injective (D.topSection hF hΦ) :=
  fun c c' h => by
  have e := congrArg (fun p => (D.circleCalculus hF hΦ).star 3 0 (pairEquiv g o W p).2) h
  simp only [pairEquiv_topSection] at e
  rw [CircleCalculus.star_star _ 0 3 _ rfl, CircleCalculus.star_star _ 0 3 _ rfl] at e
  obtain ⟨x⟩ := ‹Nonempty M›
  exact congrArg (fun a : valuedForms (𝓡 3) M W 0 => a.1 x ![]) e

/-- The integrand of two vertical sections. -/
theorem innerDensity_verticalSection (c c' : W) (x : M) :
    (pairCharts g o W).innerDensity (D.verticalSection hF hΦ c).1
        (D.verticalSection hF hΦ c').1 x = pointDensity g o x * ⟪c, c'⟫ := by
  obtain ⟨B, hB, ho, h0⟩ := D.exists_frame finrank_euclideanSpace_fin x
  obtain ⟨-, hC, -⟩ := chartBasis_spec (g := g) (o := o) (mem_extChartAt_source (I := 𝓡 3) x)
  have h1 : ∀ c i, ((D.verticalSection hF hΦ c).1 x).1 ![B i] = if i = 0 then c else 0 :=
    fun c i => by
      change D.wedgeForm 0 (constantForm M c).1 x ![B i] = _
      rw [wedgeForm_zero_frame hB h0, constantForm_apply]
  have h2 : ∀ c, ((D.verticalSection hF hΦ c).1 x).2 = 0 := fun c => rfl
  rw [innerDensity_pairCharts, sum_inner_apply_eq (chartBasis g o x x) B hC hB, h2, h2]
  simp [h1, Fin.sum_univ_three]

/-- The integrand of a vertical section and its curvature part. -/
theorem innerDensity_curvatureOp_vertical (c : W) (x : M) :
    (pairCharts g o W).innerDensity (D.curvatureOp hF hΦ (D.verticalSection hF hΦ c)).1
        (D.verticalSection hF hΦ c).1 x = pointDensity g o x * (D.curvature x * ⟪c, c⟫) := by
  obtain ⟨B, hB, ho, h0⟩ := D.exists_frame finrank_euclideanSpace_fin x
  obtain ⟨-, hC, -⟩ := chartBasis_spec (g := g) (o := o) (mem_extChartAt_source (I := 𝓡 3) x)
  have h1 : ∀ i, ((D.verticalSection hF hΦ c).1 x).1 ![B i] = if i = 0 then c else 0 :=
    fun i => by
      change D.wedgeForm 0 (constantForm M c).1 x ![B i] = _
      rw [wedgeForm_zero_frame hB h0, constantForm_apply]
  have h2 : ((D.verticalSection hF hΦ c).1 x).2 = 0 := rfl
  rw [innerDensity_pairCharts, sum_inner_apply_eq (chartBasis g o x x) B hC hB, h2]
  simp [curvatureOp_fst_apply, form_frame hB h0, ← h0, h1, Fin.sum_univ_three,
    real_inner_smul_left]

variable (g o) in
/-- The integral of a function against the volume of the metric, by the charts. -/
def densityIntegral [T2Space M] [CompactSpace M] (f : M → ℝ) : ℝ :=
  ∑ c ∈ DiracSystem.SectionCharts.chartIndex (𝓡 3) M,
    Manifold.chartIntegral (𝓡 3) volume (fun x => pointDensity g o x * f x) c
      ((Manifold.chartPartition (𝓡 3) M).1 c)

variable [T2Space M] [CompactSpace M]

/-- Constant multiples come out of the integral. -/
theorem densityIntegral_mul_const (f : M → ℝ) (r : ℝ) :
    densityIntegral g o (fun x => f x * r) = densityIntegral g o f * r := by
  simp only [densityIntegral, Finset.sum_mul, Manifold.chartIntegral]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  ring

/-- The inner product of a vertical section with itself. -/
theorem sectionInner_verticalSection (c : W) :
    (pairCharts g o W).sectionInner volume (D.verticalSection hF hΦ c).1
        (D.verticalSection hF hΦ c).1 = densityIntegral g o (fun _ => 1) * ⟪c, c⟫ := by
  rw [← densityIntegral_mul_const, DiracSystem.SectionCharts.sectionInner,
    funext (D.innerDensity_verticalSection hF hΦ c c)]
  simp [densityIntegral]

/-- **The curvature part on a vertical section** pairs by the integral of the curvature. -/
theorem sectionInner_curvatureOp_vertical (c : W) :
    (pairCharts g o W).sectionInner volume (D.curvatureOp hF hΦ (D.verticalSection hF hΦ c)).1
        (D.verticalSection hF hΦ c).1 = densityIntegral g o D.curvature * ⟪c, c⟫ := by
  rw [← densityIntegral_mul_const, DiracSystem.SectionCharts.sectionInner,
    funext (D.innerDensity_curvatureOp_vertical hF hΦ c)]
  rfl

/-- The curvature part is symmetric. -/
theorem isSymmetric_curvatureOp (hs : Φ ∈ skewCoefficients (𝓡 3) M W) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    LinearMap.IsSymmetric (D.curvatureOp hF hΦ) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  intro p q
  have h0 := (D.regularOperator_stretchedOp_add_smul hF hΦ D.isStretched_one one_pos hs
    0).isSymmetric p q
  have h1 := (D.regularOperator_stretchedOp_add_smul hF hΦ D.isStretched_one one_pos hs
    1).isSymmetric p q
  simp only [zero_smul, add_zero, one_smul, LinearMap.add_apply, inner_add_left,
    inner_add_right] at h0 h1
  linarith

variable {g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {δ : ℝ} (hg' : D.IsStretched g' δ) (hδ : 0 < δ)
  (hδ1 : δ < 1)

include hg' hδ hδ1 in
/-- The fibre part and the horizontal part are symmetric. -/
theorem isSymmetric_parts (hs : Φ ∈ skewCoefficients (𝓡 3) M W)
    (hC : (D.circleCalculus hF hΦ).IsStarInvariant) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    LinearMap.IsSymmetric (D.fibreOp hF hΦ) ∧ LinearMap.IsSymmetric (D.horizontalOp hF hΦ) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  have key : ∀ p q,
      ⟪D.fibreOp hF hΦ p, q⟫ = ⟪p, D.fibreOp hF hΦ q⟫ ∧
        ⟪D.horizontalOp hF hΦ p, q⟫ = ⟪p, D.horizontalOp hF hΦ q⟫ := fun p q => by
    have hR := D.isSymmetric_curvatureOp hF hΦ hs p q
    have h0 := (D.regularOperator_stretchedOp_add_smul hF hΦ D.isStretched_one one_pos hs
      0).isSymmetric p q
    have h1 := (D.regularOperator_stretchedOp_add_smul hF hΦ hg' hδ hs 0).isSymmetric p q
    rw [D.stretchedOp_eq hF hΦ hC one_ne_zero] at h0
    rw [D.stretchedOp_eq hF hΦ hC hδ.ne'] at h1
    simp only [zero_smul, add_zero, inv_one, one_smul, LinearMap.add_apply,
      LinearMap.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] at h0 h1 hR
    have hδi : δ⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_inv₀ hδ |>.mpr hδ1).ne'
    have hP : ⟪D.fibreOp hF hΦ p, q⟫ = ⟪p, D.fibreOp hF hΦ q⟫ :=
      mul_left_cancel₀ hδi (by rw [hR] at h0 h1; linarith)
    exact ⟨hP, by linarith⟩
  exact ⟨fun p q => (key p q).1, fun p q => (key p q).2⟩

include hg' hδ hδ1 in
/-- **The fibre part is orthogonal to the horizontal part.** -/
theorem inner_fibreOp_horizontalOp (hs : Φ ∈ skewCoefficients (𝓡 3) M W)
    (hC : (D.circleCalculus hF hΦ).IsStarInvariant) (p : (pairCharts g o W).SmoothSection) :
    (pairCharts g o W).sectionInner volume (D.fibreOp hF hΦ p).1 (D.horizontalOp hF hΦ p).1 =
      0 := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  obtain ⟨hP, hH⟩ := D.isSymmetric_parts hF hΦ hg' hδ hδ1 hs hC
  change ⟪D.fibreOp hF hΦ p, D.horizontalOp hF hΦ p⟫ = 0
  have h1 := hP p (D.horizontalOp hF hΦ p)
  have h2 := hH p (D.fibreOp hF hΦ p)
  have h3 : ⟪p, D.fibreOp hF hΦ (D.horizontalOp hF hΦ p) +
      D.horizontalOp hF hΦ (D.fibreOp hF hΦ p)⟫ = 0 := by
    rw [D.fibreOp_horizontalOp hF hΦ hC, inner_zero_right]
  rw [inner_add_right, ← h1, ← h2,
    real_inner_comm (D.fibreOp hF hΦ p) (D.horizontalOp hF hΦ p)] at h3
  linarith

end Gauge.FibreData

end
