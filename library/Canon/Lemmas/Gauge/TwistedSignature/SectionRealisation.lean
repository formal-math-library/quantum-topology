/-
The regular realisation of the twisted operators on smooth sections.
-/
import Canon.Lemmas.Gauge.TwistedSignature.ChartSymmetry
import Canon.Lemmas.Gauge.TwistedSignature.Operator
import Canon.Lemmas.Gauge.TwistedSignature.Realisation

/-!
# The realisation on smooth sections

On a closed oriented Riemannian three-manifold the twisted operators of skew coefficient forms
are, in the inner product space of smooth sections of the bundle of pairs, symmetric operators
that are systems of Dirac type in every chart, hence regular; they depend affinely and boundedly
on the form.

## Main definitions

* `Gauge.pairRealisation`: the regular realisation.

## Main results

* `Gauge.isDirac_pairOp`: the operators as systems of Dirac type.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The frame of the chart meets the hypothesis of the chart system. -/
theorem exists_basis_chartTriple (c : M) :
    ∀ z ∈ (extChartAt (𝓡 3) c).target,
      ∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) ((extChartAt (𝓡 3) c).symm z)),
        (∀ i, B i = tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z)
          ((extChartAt (𝓡 3) c).symm z) (chartTriple g o c i z)) ∧
        (∀ i j, g.inner ((extChartAt (𝓡 3) c).symm z) (B i) (B j) = if i = j then 1 else 0) ∧
        (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          o.toFun ((extChartAt (𝓡 3) c).symm z) := fun z hz => by
  obtain ⟨h1, h2⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
  exact ⟨_, fun i => by rw [h1 i, (extChartAt (𝓡 3) c).right_inv hz], h2⟩

omit [FiniteDimensional ℝ W] in
/-- A section read in the frame of a chart is the reading of its pair of forms. -/
theorem chartRead_pairEmbed (c : M) (p : (pairCharts g o W).SmoothSection)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    chartRead W c (chartTriple g o c) (pairEmbed g o W p) z =
      (pairCharts g o W).reading c p.1 z := by
  set x := (extChartAt (𝓡 3) c).symm z
  obtain ⟨h1, -⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
  have hB : ∀ i, tangentCoordChange (𝓡 3) c x x (chartTriple g o c i z) = chartBasis g o c x i :=
    fun i => by rw [h1 i, (extChartAt (𝓡 3) c).right_inv hz]
  show _ = pairCoord g o c x (p.1 x)
  refine PiLp.ext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [pairCoord_last]
    show Manifold.formInChartB (𝓡 3) c _ z ![_, _, _] = _
    rw [formInChartB_apply_three, hB, hB, hB]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  | cast i =>
    rw [pairCoord_castSucc, ← hB i]
    fin_cases i <;> exact formInChartB_apply_one _ z _

/-- **The operators in the readings.** -/
theorem reading_pairOp {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (c : M) (p : (pairCharts g o W).SmoothSection)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    (pairCharts g o W).reading c (pairOp g o Φ p).1 z =
      (∑ i, chartSymbol W (chartTriple g o c) i z (fderiv ℝ ((pairCharts g o W).reading c p.1) z
        (EuclideanSpace.basisFun (Fin 3) ℝ i))) +
        chartZeroOrder g c Φ (chartTriple g o c) z ((pairCharts g o W).reading c p.1 z) := by
  have he : chartRead W c (chartTriple g o c) (pairEmbed g o W p) =ᶠ[𝓝 z]
      (pairCharts g o W).reading c p.1 :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target c).mem_nhds hz)
      fun y hy => chartRead_pairEmbed c p hy
  rw [← chartRead_pairEmbed c _ hz, pairEmbed_pairOp hΦ]
  refine (chartRead_twistedSignature (contDiffOn_chartTriple g o c) (exists_basis_chartTriple c) _
    hz).trans ?_
  rw [he.fderiv_eq, he.self_of_nhds]

variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ W] in
/-- The coefficient of the density in a chart, through the frame of the chart. -/
theorem chartDensity_pairCharts (c : M) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    (pairCharts g o W).chartDensity c z = |frameDet (chartTriple g o c) z|⁻¹ := by
  refine (chartJac_mul_pointDensity ((extChartAt (𝓡 3) c).map_target hz)).trans ?_
  rw [(extChartAt (𝓡 3) c).right_inv hz, frameDet_eq_det]

/-- The operator of a skew form is symmetric. -/
theorem sectionInner_pairOp {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W) (p q : (pairCharts g o W).SmoothSection) :
    (pairCharts g o W).sectionInner volume (pairOp g o Φ p).1 q.1 =
      (pairCharts g o W).sectionInner volume p.1 (pairOp g o Φ q).1 := by
  refine (pairCharts g o W).sectionInner_apply_eq volume
    (fun i => EuclideanSpace.basisFun (Fin 3) ℝ i) (pairOp g o Φ)
    (a := fun c => chartSymbol W (chartTriple g o c))
    (b := fun c => chartZeroOrder g c Φ (chartTriple g o c))
    (fun c r y hy => reading_pairOp hΦ.1 c r hy) (fun c f h hf hh hs hU => ?_) p q
  set L := fun (u : EuclideanSpace ℝ (Fin 3) → PiLp 2 (fun _ : Fin 4 => W))
    (y : EuclideanSpace ℝ (Fin 3)) => (∑ i, chartSymbol W (chartTriple g o c) i y
      (fderiv ℝ u y (EuclideanSpace.basisFun (Fin 3) ℝ i))) +
        chartZeroOrder g c Φ (chartTriple g o c) y (u y)
  have key := integral_inner_chartSystem_symm (contDiffOn_chartTriple g o c)
    (exists_basis_chartTriple c) volume hΦ.1 hΦ.2 hs hU (hf.of_le (by simp))
    (hh.contDiffOn.of_le (by simp)) fun z hz => image_eq_zero_of_notMem_tsupport hz
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans
    (key.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  · by_cases hy : y ∈ tsupport h
    · exact congrArg (· * ⟪L f y, h y⟫) (chartDensity_pairCharts c (hU hy))
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · by_cases hy : y ∈ tsupport h
    · exact congrArg (· * ⟪f y, L h y⟫) (chartDensity_pairCharts c (hU hy)).symm
    · simp [image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy]

/-- The operator of a skew form is of Dirac type in the readings. -/
theorem isDirac_pairOp {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    ((pairCharts g o W).readings volume).IsDirac (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (pairOp g o Φ) (fun c => chartSymbol W (chartTriple g o (c : M)))
      (fun c => chartZeroOrder g (c : M) Φ (chartTriple g o (c : M))) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  exact
    { isSymmetric := fun p q => sectionInner_pairOp hΦ p q
      contDiffOn_symbol := fun c i => contDiffOn_chartSymbol (contDiffOn_chartTriple g o c) i
      contDiffOn_zeroOrder := fun c =>
        contDiffOn_chartZeroOrder (contDiffOn_chartTriple g o c) hΦ.1
      read_apply := fun c p x hx => by
        simp only [OrthonormalBasis.coe_toBasis]
        exact reading_pairOp hΦ.1 (c : M) p hx
      exists_gram := fun c =>
        ⟨fun i j z => ∑ k, chartTriple g o (c : M) k z i * chartTriple g o (c : M) k z j,
          fun i j => ContDiffOn.sum fun k _ =>
            ((contDiffOn_piLp 2).1 (contDiffOn_chartTriple g o (c : M) k) i).mul
              ((contDiffOn_piLp 2).1 (contDiffOn_chartTriple g o (c : M) k) j),
          fun i j z _ p q => inner_chartSymbol_add_inner i j z p q,
          fun z hz _ hp => sum_gram_inner_pos (exists_basis_chartTriple (o := o) (c : M)) hz hp⟩ }

variable (g o W) in
/-- **The regular realisation on smooth sections.** -/
def pairRealisation :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    RegularRealisation W g o (pairCharts g o W).SmoothSection :=
  letI := (pairCharts g o W).normedAddCommGroup volume
  letI := (pairCharts g o W).innerProductSpace volume
  { embed := pairEmbed g o W
    injective_embed := pairEmbed_injective
    op := pairOp g o
    eigenspace_eq := fun _ hΦ μ => eigenspace_twistedSignature_eq_map hΦ.1 μ
    regularOperator := fun _ hΦ => (isDirac_pairOp hΦ).regularOperator
    op_add_smul := fun _ hΦ _ hΨ r => pairOp_add_smul hΦ.1 hΨ.1 r
    exists_bound := fun Φ hΦ => by
      obtain ⟨C, hC⟩ := (pairCharts g o W).exists_norm_le volume (pairOp g o Φ - pairOp g o 0)
        (fun c => (contDiffOn_coefficientSymbol_frameValues hΦ.1 c).continuousOn)
        (fun c p y hy => reading_pairOp_sub hΦ.1 c p hy)
      exact ⟨C, hC⟩ }

end Gauge

end
