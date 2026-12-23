/-
The Riemannian measure and the energy density of a connection in the coordinates of a smooth
chart.
-/
import Canon.Gauge.MatrixBundle.FourManifold
import Canon.Lemmas.Gauge.ChartBridge.ChartSystem
import Canon.Lemmas.Gauge.ChartBridge.DensityAlgebra
import Canon.Lemmas.Gauge.ChartBridge.GaugedForm
import Canon.Lemmas.Gauge.EnergyQuantization.SphereMap
import Canon.Lemmas.Manifold.EllipticPatch.Volume

/-!
# The energy density in a chart

In a smooth chart the Riemannian measure is `√(det H) dy` for the Gram matrix `H` of the
coordinate frame, and the energy density of a connection is the contraction of its curvature, in
any trivialisation or local gauge, with two copies of `H⁻¹`.  For an anti-self-dual connection
`√(det H)` times the density is the density of `tr (F ∧ F)`, and the density controls the
coordinates of the curvature.

## Main definitions

* `Gauge.ChartBridge.coordEnergy`: the squared norm of a two-form from its coordinates.

## Main results

* `Gauge.ChartBridge.setLIntegral_source`, `Gauge.ChartBridge.integral_of_support_subset`: the
  measure.
* `Gauge.ChartBridge.curvatureDensity_eq`, `Gauge.ChartBridge.curvatureDensity_eq_gauged`: the
  density.
* `Gauge.ChartBridge.sqrt_det_gram_mul_curvatureDensity`: anti-self-dual connections.
* `Gauge.ChartBridge.covNormSq_le_curvatureDensity`, `Gauge.ChartBridge.exists_covNormSq_le`: the
  coordinates of the curvature.
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Bundle Topology ENNReal RealInnerProductSpace Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space basisVec pd su2Bracket su2Coord su2Matrix covNormSq)
open Gauge.EnergyQuantization (formCurv pontryagin traceRe)

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.ChartBridge

section Measure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] {e : OpenPartialHomeomorph M (Space n)}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The square root of the Gram determinant of a smooth chart is continuous. -/
theorem continuousOn_sqrt_det_gram (he : IsSmoothChart e) :
    ContinuousOn (fun y => √(gram g e y).det) e.target :=
  ((continuous_id.matrix_det).comp_continuousOn
    (continuousOn_pi.2 fun p => continuousOn_pi.2 fun q =>
      (he.contDiffOn_gram g p q).continuousOn)).sqrt

variable [MeasurableSpace M] [BorelSpace M]

/-- The Riemannian measure on the domain of a smooth chart. -/
theorem volumeMeasure_restrict_source (he : IsSmoothChart e) :
    (Riemannian.volumeMeasure g).restrict e.source =
      ((volume.restrict e.target).withDensity fun y => ENNReal.ofReal √(gram g e y).det).map
        e.symm := by
  rw [Riemannian.volumeMeasure_restrict_source_eq g he.contMDiffOn_symm,
    Riemannian.chartVolumeMeasure, restrict_withDensity e.open_target.measurableSet]
  rfl

/-- Lower integrals over the domain of a smooth chart. -/
theorem setLIntegral_source (he : IsSmoothChart e) {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (Riemannian.volumeMeasure g)) :
    ∫⁻ x in e.source, f x ∂(Riemannian.volumeMeasure g) =
      ∫⁻ y in e.target, ENNReal.ofReal √(gram g e y).det * f (e.symm y) := by
  have hf' := hf.restrict (s := e.source)
  rw [volumeMeasure_restrict_source g he] at hf' ⊢
  have hT := e.open_target.measurableSet
  have hm : AEMeasurable (fun y => ENNReal.ofReal √(gram g e y).det) (volume.restrict e.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuousOn_sqrt_det_gram g he).aemeasurable hT)
  rw [lintegral_map' hf' ((e.continuousOn_symm.aemeasurable hT).mono_ac
      (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hm
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  rfl

/-- The integral of a function supported in the domain of a smooth chart. -/
theorem integral_of_support_subset (he : IsSmoothChart e) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} (hf : AEStronglyMeasurable f (Riemannian.volumeMeasure g))
    (hfs : Function.support f ⊆ e.source) :
    ∫ x, f x ∂(Riemannian.volumeMeasure g) =
      ∫ y in e.target, √(gram g e y).det • f (e.symm y) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source)
    fun x hx => Function.notMem_support.1 fun h => hx (hfs h)]
  have hf' := hf.restrict (s := e.source)
  rw [volumeMeasure_restrict_source g he] at hf' ⊢
  have hT := e.open_target.measurableSet
  have hm : AEMeasurable (fun y => ENNReal.ofReal √(gram g e y).det) (volume.restrict e.target) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuousOn_sqrt_det_gram g he).aemeasurable hT)
  rw [integral_map ((e.continuousOn_symm.aemeasurable hT).mono_ac
      (withDensity_absolutelyContinuous _ _)) hf',
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun hT fun y _ => by
    show (ENNReal.ofReal √(gram g e y).det).toReal • _ = _
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

end Measure

section Algebra

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

omit [NormedSpace ℝ E] in
/-- A pair of vectors as an update in the first place. -/
theorem pair_fst (u v : E) : Function.update ![0, v] 0 u = ![u, v] := by
  funext k
  fin_cases k <;> rfl

omit [NormedSpace ℝ E] in
/-- A pair of vectors as an update in the second place. -/
theorem pair_snd (u v : E) : Function.update ![u, 0] 1 v = ![u, v] := by
  funext k
  fin_cases k <;> rfl

/-- An alternating form of degree two as a bilinear map. -/
def twoFormBilin (β : E [⋀^Fin 2]→L[ℝ] V) : E →ₗ[ℝ] E →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun u v => β ![u, v])
    (fun u u' v => by
      simpa [pair_fst] using β.map_update_add ![0, v] 0 u u')
    (fun c u v => by simpa [pair_fst] using β.map_update_smul ![0, v] 0 c u)
    (fun u v v' => by simpa [pair_snd] using β.map_update_add ![u, 0] 1 v v')
    (fun c u v => by simpa [pair_snd] using β.map_update_smul ![u, 0] 1 c v)

/-- The bilinear map of a form, applied. -/
@[simp] theorem twoFormBilin_apply (β : E [⋀^Fin 2]→L[ℝ] V) (u v : E) :
    twoFormBilin β u v = β ![u, v] :=
  rfl

variable {N : ℕ}

/-- The squared norm, each pair of indices once, of a matrix-valued two-form with coordinates
`T`, contracted with the inverse Gram matrix `G`. -/
def coordEnergy (G : Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  2⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, G p r * G q s * frobForm (T p q) (T r s)

/-- Conjugation by a unitary matrix preserves the inner product of matrices. -/
theorem frobForm_conj {u : Matrix (Fin N) (Fin N) ℂ} (hu : u ∈ unitary (Matrix (Fin N) (Fin N) ℂ))
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobForm (u * X * star u) (u * Y * star u) = frobForm X Y := by
  have h : star (u * X * star u) * (u * Y * star u) = u * (star X * Y) * star u := by
    rw [star_mul, star_mul, star_star]
    simp only [mul_assoc]
    rw [← mul_assoc (star u) u, (Unitary.mem_iff.1 hu).1, one_mul]
  simp only [frobForm, LinearMap.mk₂_apply]
  rw [h, Matrix.trace_mul_comm, ← mul_assoc, (Unitary.mem_iff.1 hu).1, one_mul]

/-- The energy of the coordinates is unchanged by conjugation. -/
theorem coordEnergy_conj {u : Matrix (Fin N) (Fin N) ℂ}
    (hu : u ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) (G : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    coordEnergy G (fun p q => u * T p q * star u) = coordEnergy G T := by
  simp only [coordEnergy, frobForm_conj hu]

end Algebra

section Density

variable {N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M]
  [IsManifold (𝓡 4) ∞ M] {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}
  {e : OpenPartialHomeomorph M (Space 4)} {U : Set M} {z : Space 4}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
    (fun x : M => TangentSpace (𝓡 4) x))

/-- The inverse Gram matrix of a smooth chart inverts the Gram matrix on both sides and is
symmetric. -/
theorem IsSmoothChart.inv_gram_spec (he : IsSmoothChart e) (hz : z ∈ e.target) :
    (∀ i j, (gram g e z)⁻¹ i j = (gram g e z)⁻¹ j i) ∧
      (∀ i k, ∑ j, (gram g e z)⁻¹ i j * gram g e z j k = if i = k then 1 else 0) ∧
      0 < (gram g e z).det := by
  have h := he.posDef_gram g hz
  refine ⟨fun i j => by simpa using h.inv.isHermitian.apply j i, fun i k => ?_, h.det_pos⟩
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ h.det_pos.ne'.isUnit, Matrix.one_apply]

/-- In a local gauge the coordinates of the curvature are conjugated. -/
theorem formCurv_coordGaugedForm (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    {σ : P.ι → M → Matrix (Fin N) (Fin N) ℂ} (hσ : P.IsLocalGauge U σ) (hz : z ∈ e.target)
    (hy : e.symm z ∈ U) {i : P.ι} (hi : e.symm z ∈ P.baseSet i) (p q : Fin 4) :
    formCurv (coordGaugedForm A σ e) p q z =
      σ i (e.symm z) * coordTwoForm e (A.curvature i) p q z * star (σ i (e.symm z)) :=
  curvature_coordGaugedForm (fun _ ha => (Matrix.mem_specialUnitaryGroup_iff.1 ha).1) he A hU hσ
    hz hy hi p q

/-- In each trivialisation the energy in a local gauge is the energy of the curvature. -/
theorem coordEnergy_formCurv (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    {σ : P.ι → M → Matrix (Fin N) (Fin N) ℂ} (hσ : P.IsLocalGauge U σ) (hz : z ∈ e.target)
    (hy : e.symm z ∈ U) {i : P.ι} (hi : e.symm z ∈ P.baseSet i) (G : Matrix (Fin 4) (Fin 4) ℝ) :
    coordEnergy G (fun p q => formCurv (coordGaugedForm A σ e) p q z) =
      coordEnergy G (fun p q => coordTwoForm e (A.curvature i) p q z) := by
  simp only [formCurv_coordGaugedForm he A hU hσ hz hy hi]
  exact coordEnergy_conj (Matrix.mem_specialUnitaryGroup_iff.1 (hσ.mem i _ ⟨hy, hi⟩)).1 _ _

/-- **The density in coordinates.** -/
theorem curvatureDensity_eq (he : IsSmoothChart e) (A : P.Connection) (hz : z ∈ e.target)
    {i : P.ι} (hi : e.symm z ∈ P.baseSet i) :
    A.curvatureDensity g (e.symm z) =
      coordEnergy (gram g e z)⁻¹ (fun p q => coordTwoForm e (A.curvature i) p q z) := by
  obtain ⟨hsymm, hGH, -⟩ := he.inv_gram_spec g hz
  obtain ⟨B, hB⟩ := he.exists_frame_basis hz
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) (e.symm z)) :=
    inferInstanceAs (FiniteDimensional ℝ (Space 4))
  have key : ∀ j : {j // e.symm z ∈ P.baseSet j},
      2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖A.curvature j.1 (e.symm z)
        ![stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) (e.symm z)) a,
          stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) (e.symm z)) b] p q‖ ^ 2 =
      coordEnergy (gram g e z)⁻¹ (fun p q => coordTwoForm e (A.curvature i) p q z) := by
    intro j
    have h := sum_orthonormal_eq_sum_gram frobForm (twoFormBilin (A.curvature j.1 (e.symm z)))
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) (e.symm z))) (d := fun p => frame e p z)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm hsymm hGH
    simp only [twoFormBilin_apply, frobForm_self] at h
    rw [h, ← coordEnergy_formCurv he A (P.isOpen_baseSet j.1) (MatrixBundle.isLocalGauge_transition j.1) hz
      j.2 hi, coordEnergy_formCurv he A (P.isOpen_baseSet j.1) (MatrixBundle.isLocalGauge_transition j.1) hz
      j.2 j.2]
    rfl
  have : Nonempty {j // e.symm z ∈ P.baseSet j} := ⟨⟨i, hi⟩⟩
  exact (congrArg iSup (funext key)).trans ciSup_const

/-- The density through the form of the connection in a local gauge. -/
theorem curvatureDensity_eq_gauged (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    {σ : P.ι → M → Matrix (Fin N) (Fin N) ℂ} (hσ : P.IsLocalGauge U σ) (hz : z ∈ e.target)
    (hy : e.symm z ∈ U) :
    A.curvatureDensity g (e.symm z) =
      coordEnergy (gram g e z)⁻¹ (fun p q => formCurv (coordGaugedForm A σ e) p q z) := by
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  rw [curvatureDensity_eq g he A hz hi, coordEnergy_formCurv he A hU hσ hz hy hi]

/-- Anti-self-duality in a local gauge along a positive chart. -/
theorem formCurv_antiSelfDual (o : Manifold.Orientation (𝓡 4) M) (he : IsSmoothChart e)
    {A : P.Connection} (hA : A.IsAntiSelfDual g o) (hU : IsOpen U)
    {σ : P.ι → M → Matrix (Fin N) (Fin N) ℂ} (hσ : P.IsLocalGauge U σ)
    (hpos : IsPositiveAt o e z) (hz : z ∈ e.target) (hy : e.symm z ∈ U) (p q : Fin 4) :
    √(gram g e z).det • ∑ r, ∑ s, ((gram g e z)⁻¹ p r * (gram g e z)⁻¹ q s) •
        formCurv (coordGaugedForm A σ e) r s z =
      -CurvatureEstimates.dualForm (fun i j => formCurv (coordGaugedForm A σ e) i j z) p q := by
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  have h := antiSelfDual_map
    ((LinearMap.mulRight ℝ (star (σ i (e.symm z)))).comp (LinearMap.mulLeft ℝ (σ i (e.symm z))))
    ((hodgeStar_eq_neg_iff_chart g o hpos _).1 (hA i _ hi)) p q
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h
  simpa only [formCurv_coordGaugedForm he A hU hσ hz hy hi] using h

end Density

section SpecialUnitaryTwo

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M]
  [IsManifold (𝓡 4) ∞ M] {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
  {e : OpenPartialHomeomorph M (Space 4)} {U : Set M} {z : Space 4}
  {σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
    (fun x : M => TangentSpace (𝓡 4) x))

/-- The curvature in a local gauge is the matrix of the curvature of the coordinates. -/
theorem formCurv_coordGaugedForm_eq_su2Matrix (he : IsSmoothChart e) (A : P.Connection)
    (hU : IsOpen U) (hσ : P.IsLocalGauge U σ) (hz : z ∈ e.target) (hy : e.symm z ∈ U)
    (p q : Fin 4) :
    formCurv (coordGaugedForm A σ e) p q z = su2Matrix
      (CurvatureEstimates.curv su2Bracket (fun i y => su2Coord (coordGaugedForm A σ e i y)) p q z) :=
  (su2Matrix_curv_su2Coord (e.symm.isOpen_inter_preimage hU)
    (contDiffOn_coordGaugedForm (fun _ ha => (Matrix.mem_specialUnitaryGroup_iff.1 ha).1) he A hU
      hσ)
    (fun i _ hx => coordGaugedForm_mem_lieAlgebra he A hU hσ hx.1 hx.2 i) ⟨hz, hy⟩ p q).symm

/-- **For an anti-self-dual connection the density is that of `tr (F ∧ F)`.** -/
theorem sqrt_det_gram_mul_curvatureDensity (o : Manifold.Orientation (𝓡 4) M)
    (he : IsSmoothChart e) {A : P.Connection} (hA : A.IsAntiSelfDual g o) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) (hpos : IsPositiveAt o e z) (hz : z ∈ e.target)
    (hy : e.symm z ∈ U) :
    √(gram g e z).det * A.curvatureDensity g (e.symm z) =
      pontryagin traceRe (coordGaugedForm A σ e) z := by
  have h := density_mul_eq_of_antiSelfDual frobForm
    (fun p q => formCurv_antiSelfDual g o he hA hU hσ hpos hz hy p q)
  rw [curvatureDensity_eq_gauged g he A hU hσ hz hy, coordEnergy, h, pontryagin, one_div]
  refine congrArg (fun φ => (4 : ℝ)⁻¹ * EnergyQuantization.alt4 φ) ?_
  funext i j k l
  have hskew : star (formCurv (coordGaugedForm A σ e) i j z) =
      -formCurv (coordGaugedForm A σ e) i j z := by
    rw [formCurv_coordGaugedForm_eq_su2Matrix he A hU hσ hz hy]
    exact CurvatureEstimates.star_su2Matrix _
  rw [frobForm_of_skew hskew, neg_neg, EnergyQuantization.traceRe_apply]

/-- The density bounds the coordinates of the curvature in a local gauge. -/
theorem covNormSq_le_curvatureDensity (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) (hz : z ∈ e.target) (hy : e.symm z ∈ U) :
    covNormSq su2Bracket (fun i y => su2Coord (coordGaugedForm A σ e i y)) 0 z ≤
      (∑ p, gram g e z p p) ^ 2 * A.curvatureDensity g (e.symm z) := by
  obtain ⟨hsymm, hGH, -⟩ := he.inv_gram_spec g hz
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  set C := fun p q => CurvatureEstimates.curv su2Bracket
    (fun i y => su2Coord (coordGaugedForm A σ e i y)) p q z
  have hsum : covNormSq su2Bracket (fun i y => su2Coord (coordGaugedForm A σ e i y)) 0 z =
      ∑ p, ∑ q, ‖C p q‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' fun p q => ‖C p q‖ ^ 2]
    exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ _ fun I => rfl
  have hC : ∀ p q, C p q = su2Coord
      (σ i (e.symm z) * coordTwoForm e (A.curvature i) p q z * star (σ i (e.symm z))) := fun p q => by
    rw [← formCurv_coordGaugedForm he A hU hσ hz hy hi p q,
      formCurv_coordGaugedForm_eq_su2Matrix he A hU hσ hz hy,
      CurvatureEstimates.su2Coord_su2Matrix]
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) (e.symm z)) :=
    inferInstanceAs (FiniteDimensional ℝ (Space 4))
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Space 3 := (su2Coord : _ →ₗ[ℝ] Space 3).comp
    ((LinearMap.mulRight ℝ (star (σ i (e.symm z)))).comp (LinearMap.mulLeft ℝ (σ i (e.symm z))))
  set F := (twoFormBilin (A.curvature i (e.symm z))).compr₂ L
  set b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) (e.symm z))
  have hF : ∀ p q, F (frame e p z) (frame e q z) = C p q := fun p q => by
    rw [hC]
    rfl
  have h1 := sum_norm_sq_le_gram_mul F b (fun p => frame e p z)
  have h2 := sum_orthonormal_eq_sum_gram (innerₗ (Space 3)) F b (d := fun p => frame e p z)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm hsymm hGH
  simp only [hF, innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h1 h2
  rw [hsum]
  refine h1.trans (le_of_eq (congrArg₂ (· * ·)
    (congrArg (· ^ 2) (Finset.sum_congr rfl fun p _ => (real_inner_self_eq_norm_sq _).symm)) ?_))
  rw [h2, curvatureDensity_eq_gauged g he A hU hσ hz hy, coordEnergy]
  simp only [formCurv_coordGaugedForm_eq_su2Matrix he A hU hσ hz hy, frobForm_su2Matrix,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- Over a compact part of the coordinates the curvature in every local gauge is bounded by a
multiple of the density of the energy. -/
theorem exists_covNormSq_le (he : IsSmoothChart e) {K : Set (Space 4)} (hK : IsCompact K)
    (hKt : K ⊆ e.target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (A : P.Connection) (U : Set M) (σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ), IsOpen U →
      P.IsLocalGauge U σ → ∀ z ∈ K, e.symm z ∈ U →
        covNormSq su2Bracket (fun i y => su2Coord (coordGaugedForm A σ e i y)) 0 z ≤
          C * (√(gram g e z).det * A.curvatureDensity g (e.symm z)) := by
  have hne : ∀ z ∈ K, √(gram g e z).det ≠ 0 := fun z hz =>
    (Real.sqrt_pos.2 (he.inv_gram_spec g (hKt hz)).2.2).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (((continuousOn_finsetSum Finset.univ fun p _ =>
        ((he.contDiffOn_gram g p p).continuousOn.mono hKt)).pow 2).div
      ((continuousOn_sqrt_det_gram g he).mono hKt) hne)
  refine ⟨max C 0, le_max_right _ _, fun P A U σ hU hσ z hz hy => ?_⟩
  have h0 : 0 ≤ A.curvatureDensity g (e.symm z) :=
    Real.iSup_nonneg fun _ => by positivity
  refine (covNormSq_le_curvatureDensity g he A hU hσ (hKt hz) hy).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h0
  have hs := Real.sqrt_pos.2 (he.inv_gram_spec g (hKt hz)).2.2
  rw [← div_le_iff₀ hs]
  exact ((le_abs_self _).trans (hC z hz)).trans (le_max_left _ _)

end SpecialUnitaryTwo

end Gauge.ChartBridge

end
