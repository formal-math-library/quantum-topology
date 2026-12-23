/-
The inner product of pairs of forms for a second metric.
-/
import Canon.Lemmas.Gauge.TwistedSignature.MetricChange.Coefficient

/-!
# The inner product of a second metric

In a frame of a metric `g` the integrand of the inner product of `g'` is that of `g` with the
changes of order zero inserted. So the two squared norms of a pair differ by little when these
changes are uniformly near the identity.

## Main results

* `Gauge.innerDensity_pairCharts_change`: the integrand.
* `Gauge.abs_sectionInner_change_sub_le`: nearby metrics give nearby norms.
-/

open Module Matrix Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

variable (W) in
/-- The endomorphism that carries the inner product of a second metric in a frame. -/
def innerChange (G : Matrix (Fin 3) (Fin 3) ℝ) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  slotMap W (changeFactor G • cyclicCofactor G) (changeFactor G)

omit [FiniteDimensional ℝ W] in
/-- The quadratic form of the change in coordinates that factor the matrix. -/
theorem inner_innerChange_eq {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : 0 < R.det)
    {f f' : PiLp 2 (fun _ : Fin 4 => W)}
    (hf : ∀ i : Fin 3, f i.castSucc = ∑ k, R k i • f' k.castSucc)
    (hl : f (Fin.last 3) = R.det • f' (Fin.last 3)) :
    ⟪f, innerChange W (Rᵀ * R) f⟫ = R.det * ⟪f', f'⟫ := by
  have hcof : ∀ i, ∑ j, cyclicCofactor (Rᵀ * R) i j • f j.castSucc =
      R.det • ∑ k, cyclicCofactor R k i • f' k.castSucc := fun i => by
    simp only [hf, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← Finset.sum_smul, sum_cyclicCofactor_transpose_mul_self]
  have hcol : ∀ k, ∑ i, cyclicCofactor R k i • f i.castSucc = R.det • f' k.castSucc := fun k => by
    simp only [hf, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h : ∀ l, ∑ i, cyclicCofactor R k i * R l i = if l = k then R.det else 0 := fun l => by
      rw [← sum_mul_cyclicCofactor R l k]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [← Finset.sum_smul, h, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  have hfac : changeFactor (Rᵀ * R) = R.det⁻¹ := by
    rw [changeFactor, sqrt_det_transpose_mul_self hR]
  have h1 : ∀ i : Fin 3, innerChange W (Rᵀ * R) f i.castSucc =
      ∑ k, cyclicCofactor R k i • f' k.castSucc := fun i => by
    rw [innerChange, slotMap_apply_castSucc]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hcof, hfac]
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have h2 : innerChange W (Rᵀ * R) f (Fin.last 3) = f' (Fin.last 3) := by
    rw [innerChange, slotMap_apply_last, hl, hfac, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc (n := 3), h1, h2, inner_sum,
    real_inner_smul_right, hl, real_inner_smul_left, mul_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  calc ∑ i, cyclicCofactor R k i * ⟪f i.castSucc, f' k.castSucc⟫ =
        ⟪∑ i, cyclicCofactor R k i • f i.castSucc, f' k.castSucc⟫ := by
          simp [sum_inner, real_inner_smul_left]
    _ = _ := by rw [hcol, real_inner_smul_left]

omit [FiniteDimensional ℝ W] in
/-- **The integrand of the inner product of a second metric**, in the frame of a chart. -/
theorem innerDensity_pairCharts_change
    (p : ∀ x : M, PairFibre W x) {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source) :
    (pairCharts g' o W).innerDensity p p x = pointDensity g o x *
      ⟪pairCoord g o c x (p x),
        innerChange W (gramMatrix g' (chartBasis g o c x)) (pairCoord g o c x (p x))⟫ := by
  obtain ⟨-, -, ho⟩ := chartBasis_spec (g := g) (o := o) hx
  obtain ⟨-, hB', ho'⟩ := chartBasis_spec (g := g') (o := o) hx
  obtain ⟨R, hR, hpos, hG, -⟩ := exists_sqrt_det_gramMatrix _ _ ho hB' ho'
  rw [(pairCharts g' o W).innerDensity_eq (fun _ => Submodule.mem_top) (fun _ => Submodule.mem_top)
    hx, hG]
  set B := chartBasis g o c x with hBdef
  set B' := chartBasis g' o c x with hB'def
  have hf : ∀ i : Fin 3, pairCoord g o c x (p x) i.castSucc =
      ∑ k, R k i • pairCoord g' o c x (p x) k.castSucc := fun i => by
    simp only [pairCoord_castSucc, ← hBdef, ← hB'def]
    rw [apply_one_eq_sum B' hB' _ (B i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [hR]
    conv_lhs => rw [← B'.sum_repr (B i), map_sum]
    simp [hB', Finset.sum_ite_eq]
  have hdet : B'.det (fun j => B j) = R.det := by
    rw [Basis.det_apply]
    exact congrArg Matrix.det (Matrix.ext fun k i => (hR i k).symm)
  have hl : pairCoord g o c x (p x) (Fin.last 3) =
      R.det • pairCoord g' o c x (p x) (Fin.last 3) := by
    simp only [pairCoord_last, ← hBdef, ← hB'def]
    rw [← hdet]
    exact apply_eq_det_smul B' (p x).2.toAlternatingMap fun j => B j
  rw [inner_innerChange_eq hpos hf hl]
  -- the densities
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hd := apply_eq_det_smul B' (b.det : TangentSpace (𝓡 3) x [⋀^Fin 3]→ₗ[ℝ] ℝ) fun j => B j
  have htr : ∀ (h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)),
      b.det (fun i => (chartBasis h o c x i : EuclideanSpace ℝ (Fin 3))) =
        (tangentCoordChange (𝓡 3) c x x).det *
          b.det fun i => chartTriple h o c i (extChartAt (𝓡 3) c x) := fun h => by
    rw [← Basis.det_comp]
    exact congrArg _ (funext fun i => (chartBasis_spec hx).1 i)
  have key : (tangentCoordChange (𝓡 3) c x x).det *
      (b.det fun i => chartTriple g o c i (extChartAt (𝓡 3) c x)) =
      R.det * ((tangentCoordChange (𝓡 3) c x x).det *
        b.det fun i => chartTriple g' o c i (extChartAt (𝓡 3) c x)) := by
    rw [← htr, ← htr, ← hdet]
    exact hd
  have hA : (tangentCoordChange (𝓡 3) c x x).det ≠ 0 := by
    intro h0
    have h := (b.isUnit_det (B' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))).ne_zero
    exact h ((htr g').trans (by rw [h0, zero_mul]))
  rw [mul_left_comm] at key
  have hq := mul_left_cancel₀ hA key
  have hJ := (pairCharts g' o W).density_pos c x hx
  have hJ0 : Manifold.chartJac (𝓡 3) c x ≠ 0 := left_ne_zero_of_mul hJ.ne'
  have hdens : pointDensity g' o x = pointDensity g o x * R.det := by
    refine mul_left_cancel₀ hJ0 ?_
    rw [← mul_assoc, chartJac_mul_pointDensity hx, chartJac_mul_pointDensity hx, hq, abs_mul,
      abs_of_pos hpos, mul_inv]
    field_simp
    rfl
  show pointDensity g' o x * _ = _
  rw [hdens, mul_assoc]
  rfl

variable [T2Space M] [CompactSpace M] (μ : Measure (EuclideanSpace ℝ (Fin 3)))
  [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ W] in
/-- **Nearby metrics give nearby norms.** -/
theorem abs_sectionInner_change_sub_le {η : ℝ}
    (hη : ∀ c ∈ DiracSystem.SectionCharts.chartIndex (𝓡 3) M,
      ∀ z ∈ extChartAt (𝓡 3) c '' tsupport ((Manifold.chartPartition (𝓡 3) M).1 c),
        ‖innerChange W (chartGram g g' o c z) - innerChange W (chartGram g g o c z)‖ ≤ η)
    (p : (pairCharts g o W).sections) (hp' : p.1 ∈ (pairCharts g' o W).sections) :
    |(pairCharts g' o W).sectionInner μ p.1 p.1 - (pairCharts g o W).sectionInner μ p.1 p.1| ≤
      η * (pairCharts g o W).sectionInner μ p.1 p.1 := by
  simp only [DiracSystem.SectionCharts.sectionInner, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  set ρ := (Manifold.chartPartition (𝓡 3) M).1 c with hρdef
  have hsupp := DiracSystem.SectionCharts.tsupport_chartPartition (I := 𝓡 3) c
  have hi := (pairCharts g o W).integrableOn_innerDensity μ p p c ρ.contMDiff.continuous hsupp
  have hi' := (pairCharts g' o W).integrableOn_innerDensity μ ⟨_, hp'⟩ ⟨_, hp'⟩ c
    ρ.contMDiff.continuous hsupp
  have hm := Manifold.measurableSet_extChartAt_target (𝓡 3) c
  simp only [Manifold.chartIntegral]
  rw [← integral_sub hi' hi, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans
    (setIntegral_mono_on (hi'.sub hi).abs (hi.const_mul η) hm fun z hz => ?_)
  set x := (extChartAt (𝓡 3) c).symm z with hxdef
  have hx : x ∈ (extChartAt (𝓡 3) c).source := (extChartAt (𝓡 3) c).map_target hz
  by_cases h0 : ρ x = 0
  · simp [h0]
  have hz' : z ∈ extChartAt (𝓡 3) c '' tsupport ρ :=
    ⟨x, subset_tsupport _ h0, (extChartAt (𝓡 3) c).right_inv hz⟩
  have hK : 0 ≤ ρ x * Manifold.chartJac (𝓡 3) c x * pointDensity g o x :=
    mul_assoc (ρ x) _ _ ▸ mul_nonneg ((Manifold.chartPartition (𝓡 3) M).1.nonneg c x)
      ((pairCharts g o W).density_pos c x hx).le
  obtain ⟨r, hr⟩ : ∃ r, pairCoord g o c x (p.1 x) = r := ⟨_, rfl⟩
  have hb := hη c hc z hz'
  simp only [smul_eq_mul, innerDensity_pairCharts_change (g := g) (g' := g') p.1 hx,
    innerDensity_pairCharts_change (g := g) (g' := g) p.1 hx, hr]
  have hself : ⟪r, innerChange W (gramMatrix g (chartBasis g o c x)) r⟫ = ‖r‖ ^ 2 := by
    have h := innerDensity_pairCharts_change (g := g) (g' := g) (o := o) p.1 hx
    rw [(pairCharts g o W).innerDensity_eq (fun _ => Submodule.mem_top)
      (fun _ => Submodule.mem_top) hx, hr] at h
    rw [← real_inner_self_eq_norm_sq]
    refine (mul_left_cancel₀ ?_ h).symm.trans ?_
    · exact right_ne_zero_of_mul ((pairCharts g o W).density_pos c x hx).ne'
    · rw [← hr]
      rfl
  calc |ρ x * Manifold.chartJac (𝓡 3) c x *
          (pointDensity g o x * ⟪r, innerChange W (gramMatrix g' (chartBasis g o c x)) r⟫) -
        ρ x * Manifold.chartJac (𝓡 3) c x *
          (pointDensity g o x * ⟪r, innerChange W (gramMatrix g (chartBasis g o c x)) r⟫)|
      = ρ x * Manifold.chartJac (𝓡 3) c x * pointDensity g o x *
          |⟪r, (innerChange W (chartGram g g' o c z) -
            innerChange W (chartGram g g o c z)) r⟫| := by
        rw [← mul_assoc, ← mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hK, _root_.sub_apply,
          inner_sub_right]
        rfl
    _ ≤ ρ x * Manifold.chartJac (𝓡 3) c x * pointDensity g o x * (η * ‖r‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hK
        refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
        ring
    _ = _ := by rw [hself]; ring

end Gauge

end
