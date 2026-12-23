/-
Symmetry of the twisted odd signature operator read in a chart.
-/
import Canon.Lemmas.Analysis.DiracSystem.Symmetric
import Canon.Lemmas.Analysis.FrameDivergence
import Canon.Lemmas.Gauge.TwistedSignature.ChartSystem

/-!
# Symmetry of the twisted signature operator in a chart

For coefficients with skew values, the system that reads the twisted signature operator in a
chart with an orthonormal frame `q` is symmetric for the density `|det q|⁻¹` of the volume:
the skew part of the term of order zero is the divergence of the symbol.

## Main results

* `Gauge.inner_chartZeroOrder_sub`: the skew part of the term of order zero.
* `Gauge.integral_inner_chartSystem_symm`: symmetry of the system.
-/

open Module Set MeasureTheory
open scoped RealInnerProductSpace Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-- The determinant of a moving frame is that of the frame in the standard basis. -/
theorem frameDet_eq_det (q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    frameDet q y = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun k => q k y := by
  rw [Basis.det_apply, frameDet, ← Matrix.det_transpose]
  rfl

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}
  {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  {q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The components of the brackets are skew in the two fields. -/
theorem frameBracket_swap (z : EuclideanSpace ℝ (Fin 3)) (j k m : Fin 3) :
    frameBracket g x₀ q z k j m = -frameBracket g x₀ q z j k m := by
  rw [frameBracket, frameBracket, ← neg_sub (fderiv ℝ (q k) z (q j z)),
    ← neg_one_smul ℝ (fderiv ℝ (q k) z (q j z) - _), Manifold.metricInChart_smul_left, neg_one_mul]

/-- For skew coefficients, the skew part of the term of order zero is a combination of the
constant parts of the symbol by the traces of the brackets. -/
theorem inner_chartZeroOrder_sub
    (hskew : ∀ (x : M) (v : Fin 1 → TangentSpace (𝓡 3) x) (p r : W),
      ⟪Φ x v p, r⟫ + ⟪p, Φ x v r⟫ = 0)
    (z : EuclideanSpace ℝ (Fin 3)) (p r : PiLp 2 (fun _ : Fin 4 => W)) :
    ⟪chartZeroOrder g x₀ Φ q z p, r⟫ - ⟪p, chartZeroOrder g x₀ Φ q z r⟫ =
      ∑ k, (∑ j, frameBracket g x₀ q z j k j) * ⟪signatureSymbol W k p, r⟫ := by
  have hφ : ∀ k a b, ⟪a, Manifold.formInChartB (𝓡 3) x₀ Φ z ![q k z] b⟫ =
      -⟪Manifold.formInChartB (𝓡 3) x₀ Φ z ![q k z] a, b⟫ := fun k a b => by
    rw [Manifold.formInChart_apply]
    linarith [hskew ((extChartAt (𝓡 3) x₀).symm z)
      (fun i => tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
        ((extChartAt (𝓡 3) x₀).symm z) (![q k z] i)) a b]
  have h00 : ∀ j, frameBracket g x₀ q z j j j = 0 := fun j => by
    linarith [frameBracket_swap (g := g) (x₀ := x₀) (q := q) z j j j]
  simp only [PiLp.inner_apply, chartZeroOrder, blockMap_apply, signatureSymbol_apply,
    Fin.sum_univ_three, Fin.sum_univ_four, h00]
  simp [signatureMatrix, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hφ]
  rw [frameBracket_swap z 0 1 1, frameBracket_swap z 1 2 2, frameBracket_swap z 2 0 0]
  ring

variable (hq : ∀ i, ContDiffOn ℝ ∞ (q i) (extChartAt (𝓡 3) x₀).target)
  (hB : ∀ z ∈ (extChartAt (𝓡 3) x₀).target,
  ∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z)),
    (∀ i, B i = tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
      ((extChartAt (𝓡 3) x₀).symm z) (q i z)) ∧
    (∀ i j, g.inner ((extChartAt (𝓡 3) x₀).symm z) (B i) (B j) = if i = j then 1 else 0) ∧
    (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      o.toFun ((extChartAt (𝓡 3) x₀).symm z))

include hB in
/-- The determinant of the frame does not vanish. -/
theorem frameDet_ne_zero {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) : frameDet q z ≠ 0 := by
  rw [frameDet_eq_det]
  let c := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_frame hB hz) (by simp)
  have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det c).ne_zero
  simpa [c] using h

include hq hB in
/-- The density of the volume in the frame is smooth. -/
theorem contDiffOn_inv_abs_frameDet :
    ContDiffOn ℝ ∞ (fun z => |frameDet q z|⁻¹) (extChartAt (𝓡 3) x₀).target :=
  ((contDiffOn_frameDet hq).norm ℝ fun _ hz => frameDet_ne_zero hB hz).inv
    fun _ hz => norm_ne_zero_iff.2 (frameDet_ne_zero hB hz)

include hq hB in
/-- The divergence of the symbol for the density of the volume. -/
theorem sum_fderiv_density_smul_chartSymbol {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    ∑ i, fderiv ℝ (fun y => |frameDet q y|⁻¹ • chartSymbol W q i y) z
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      ∑ k, (|frameDet q z|⁻¹ * ∑ j, frameBracket g x₀ q z j k j) • signatureSymbol W k := by
  have hnhds := (isOpen_extChartAt_target (I := 𝓡 3) x₀).mem_nhds hz
  have hdq : ∀ k, DifferentiableAt ℝ (q k) z := fun k =>
    ((hq k).contDiffAt hnhds).differentiableAt (by simp)
  have hdiv := fun k => sum_fderiv_inv_abs_frameDet_mul hdq (frameDet_ne_zero hB hz)
    (c := frameBracket g x₀ q z) (fun j k => (sum_metricInChart_smul_frame hB hz _).symm) k
  have hd : ∀ k i, DifferentiableAt ℝ (fun y => |frameDet q y|⁻¹ * q k y i) z := fun k i =>
    (((contDiffOn_inv_abs_frameDet hq hB).mul ((contDiffOn_piLp 2).1 (hq k) i)).contDiffAt
      hnhds).differentiableAt (by simp)
  have he : ∀ i, (fun y => |frameDet q y|⁻¹ • chartSymbol W q i y) =
      fun y => ∑ k, (|frameDet q y|⁻¹ * q k y i) • signatureSymbol W k := fun i => by
    funext y
    simp [chartSymbol, Finset.smul_sum, smul_smul]
  simp only [he]
  rw [Finset.sum_congr rfl fun i _ => show
      fderiv ℝ (fun y => ∑ k, (|frameDet q y|⁻¹ * q k y i) • signatureSymbol W k) z
          (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        ∑ k, fderiv ℝ (fun y => |frameDet q y|⁻¹ * q k y i) z
          (EuclideanSpace.basisFun (Fin 3) ℝ i) • signatureSymbol W k by
    rw [(HasFDerivAt.fun_sum fun k _ =>
      ((hd k i).hasFDerivAt.smul_const (signatureSymbol W k))).fderiv]
    simp]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hdiv]

variable (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]

include hq hB in
/-- **The system of the twisted signature operator in a chart is symmetric** for the density of the
volume, against maps with compact support in the chart. -/
theorem integral_inner_chartSystem_symm (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hskew : ∀ (x : M) (v : Fin 1 → TangentSpace (𝓡 3) x) (p r : W),
      ⟪Φ x v p, r⟫ + ⟪p, Φ x v r⟫ = 0)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKU : K ⊆ (extChartAt (𝓡 3) x₀).target)
    {u w : EuclideanSpace ℝ (Fin 3) → PiLp 2 (fun _ : Fin 4 => W)}
    (hu : ContDiffOn ℝ 1 u (extChartAt (𝓡 3) x₀).target)
    (hw : ContDiffOn ℝ 1 w (extChartAt (𝓡 3) x₀).target) (hw0 : ∀ z ∉ K, w z = 0) :
    ∫ z, |frameDet q z|⁻¹ * ⟪(∑ i, chartSymbol W q i z
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 3) ℝ i))) +
          chartZeroOrder g x₀ Φ q z (u z), w z⟫ ∂μ =
      ∫ z, |frameDet q z|⁻¹ * ⟪u z, (∑ i, chartSymbol W q i z
        (fderiv ℝ w z (EuclideanSpace.basisFun (Fin 3) ℝ i))) +
          chartZeroOrder g x₀ Φ q z (w z)⟫ ∂μ := by
  refine DiracSystem.integral_density_inner_symm (isOpen_extChartAt_target x₀) hK hKU _
    ((contDiffOn_inv_abs_frameDet hq hB).of_le (by simp))
    (fun i => (contDiffOn_chartSymbol (W := W) hq i).of_le (by simp))
    (contDiffOn_chartZeroOrder hq hΦ).continuousOn (fun i z _ => inner_chartSymbol_left i z)
    (fun z hz p r => ?_) hu hw hw0
  rw [inner_chartZeroOrder_sub hskew, ← sum_inner, ← _root_.sum_apply,
    sum_fderiv_density_smul_chartSymbol hq hB hz, _root_.sum_apply, sum_inner, Finset.mul_sum]
  simp [real_inner_smul_left, mul_assoc]

end Gauge

end
