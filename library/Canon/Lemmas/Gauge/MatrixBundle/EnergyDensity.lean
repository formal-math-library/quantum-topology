/-
The energy density of a connection on a bundle over a Riemannian four-manifold.
-/
import Canon.Lemmas.Gauge.ChartBridge.Chart
import Canon.Lemmas.Gauge.ChartBridge.DensityAlgebra
import Canon.Lemmas.Gauge.ChartBridge.Duality
import Canon.Lemmas.Gauge.MatrixBundle.ChernWeil
import Canon.Lemmas.Gauge.SpecialUnitary

/-!
# The energy density of a connection

The curvatures of a connection in two trivialisations are conjugate, so the supremum defining
`Gauge.MatrixBundle.Connection.curvatureDensity` is the value in any trivialisation.  In any
basis of the tangent space it is half the contraction with the inverse Gram matrix, which makes
it continuous.

## Main results

* `Gauge.MatrixBundle.Connection.curvature_change`: the curvature changes by conjugation.
* `Gauge.MatrixBundle.Connection.curvatureDensity_eq_sum_gram`: the density in any basis.
* `Gauge.MatrixBundle.Connection.curvatureDensity_nonneg`,
  `Gauge.MatrixBundle.Connection.continuous_curvatureDensity`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology Bundle Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space basisVec pd)
open Gauge.EnergyQuantization Gauge.ChartBridge

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.MatrixBundle.Connection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {N : ℕ} {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4) (fun x : M => TangentSpace (𝓡 4) x))
  (A : P.Connection) {i j : P.ι} {x : M}

/-- The value of the curvature on two vectors of the chart at the point is its value in that
chart. -/
theorem curvature_apply_basisVec (hi : x ∈ P.baseSet i) (p q : Fin 4) :
    A.curvature i x ![(basisVec p : TangentSpace (𝓡 4) x), basisVec q] =
      formCurv (A.chartCoeff i x) p q (extChartAt (𝓡 4) x x) := by
  rw [← A.formInChartB_curvature ⟨mem_extChartAt_target x, by simpa using hi⟩,
    Manifold.formInChart_extChartAt_self (A.curvature i) x]
  rfl

/-- **On an overlap the curvature is conjugated by the transition function.** -/
theorem curvature_change (hi : x ∈ P.baseSet i) (hj : x ∈ P.baseSet j)
    (v w : TangentSpace (𝓡 4) x) :
    A.curvature j x ![v, w] =
      P.transition j i x * A.curvature i x ![v, w] * P.transition i j x := by
  have hz : ∀ k, x ∈ P.baseSet k → extChartAt (𝓡 4) x x ∈ P.chartDomain k x := fun k hk =>
    ⟨mem_extChartAt_target x, by simpa using hk⟩
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin N) (Fin N) ℂ) (P.transition j i x)
      (P.transition i j x)
  have h : A.curvature j x = L.compContinuousAlternatingMap (A.curvature i x) :=
    ContinuousAlternatingMap.ext_pair_of_basis (W := Space 4)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis fun p q _ => by
        have h := A.formCurv_change (hz i hi) (hz j hj) p q
        rw [← A.curvature_apply_basisVec hi, ← A.curvature_apply_basisVec hj,
          extChartAt_to_inv] at h
        simp only [basisVec] at h
        simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        exact h.trans rfl
  rw [h]
  rfl

/-- The Frobenius product of values of the curvature does not depend on the trivialisation. -/
theorem frobForm_curvature_change (hi : x ∈ P.baseSet i) (hj : x ∈ P.baseSet j)
    (v w v' w' : TangentSpace (𝓡 4) x) :
    frobForm (A.curvature j x ![v, w]) (A.curvature j x ![v', w']) =
      frobForm (A.curvature i x ![v, w]) (A.curvature i x ![v', w']) := by
  rw [A.curvature_change hi hj, A.curvature_change hi hj]
  obtain ⟨hu, hs⟩ := transition_mem_unitary_and_star (P := P) (y := x) ⟨hi, hj⟩
  have h1 : P.transition i j x * P.transition j i x = 1 := by
    rw [← hs]
    exact (Unitary.mem_iff.1 hu).2
  generalize A.curvature i x ![v, w] = X
  generalize A.curvature i x ![v', w'] = Y
  simp only [frobForm, LinearMap.mk₂_apply]
  rw [← hs]
  simp only [star_mul, star_star, mul_assoc]
  rw [← mul_assoc (P.transition i j x) (star (P.transition i j x)), (Unitary.mem_iff.1 hu).2,
    one_mul, Matrix.trace_mul_comm]
  simp only [mul_assoc, (Unitary.mem_iff.1 hu).2, mul_one]

/-- The values of the curvature are skew-Hermitian. -/
theorem star_curvature (hi : x ∈ P.baseSet i) (v w : TangentSpace (𝓡 4) x) :
    star (A.curvature i x ![v, w]) = -A.curvature i x ![v, w] := by
  have hval : ∀ z ∈ P.chartDomain i x, ∀ p, star (A.chartCoeff i x p z) = -A.chartCoeff i x p z :=
    fun z hz p => by
      rw [chartCoeff, Manifold.formInChart_apply]
      exact ((mem_lieAlgebra_specialUnitaryGroup_iff _).1
        (A.mem_lieAlgebra i _ hz.2 _)).1
  have hz : extChartAt (𝓡 4) x x ∈ P.chartDomain i x :=
    ⟨mem_extChartAt_target x, by simpa using hi⟩
  have hpd : ∀ p q, star (pd p (A.chartCoeff i x q) (extChartAt (𝓡 4) x x)) =
      -pd p (A.chartCoeff i x q) (extChartAt (𝓡 4) x x) := fun p q => by
    have h : (fun y => star (A.chartCoeff i x q y)) =ᶠ[𝓝 (extChartAt (𝓡 4) x x)]
        fun y => -A.chartCoeff i x q y :=
      eventually_of_mem ((isOpen_chartDomain_four i x).mem_nhds hz) fun y hy => hval y hy q
    have h' := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_star, fderiv_fun_neg] at h'
    exact congrArg (fun L : Space 4 →L[ℝ] Matrix (Fin N) (Fin N) ℂ => L (basisVec p)) h'
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (starL' ℝ : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] Matrix (Fin N) (Fin N) ℂ).toContinuousLinearMap
  have h : L.compContinuousAlternatingMap (A.curvature i x) = -A.curvature i x :=
    ContinuousAlternatingMap.ext_pair_of_basis (W := Space 4)
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis fun p q _ => by
        have e := A.curvature_apply_basisVec hi p q
        simp only [basisVec] at e
        simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        refine (congrArg star e).trans (Eq.trans ?_ (congrArg Neg.neg e).symm)
        simp only [formCurv, star_add, star_sub, star_mul, hpd, hval _ hz]
        noncomm_ring
  exact DFunLike.congr_fun h ![v, w]

/-- The density is not negative. -/
theorem curvatureDensity_nonneg (x : M) : 0 ≤ A.curvatureDensity g x :=
  Real.iSup_nonneg fun _ => by positivity

/-- **The density in a basis.**  In any basis of the tangent space, with `G` the inverse of its
Gram matrix, and in any trivialisation at the point. -/
theorem curvatureDensity_eq_sum_gram (hi : x ∈ P.baseSet i)
    (d : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)) {G : Fin 4 → Fin 4 → ℝ}
    (hsymm : ∀ p q, G p q = G q p)
    (hG : ∀ p r, ∑ q, G p q * g.inner x (d q) (d r) = if p = r then 1 else 0) :
    A.curvatureDensity g x = 2⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, G p r * G q s *
      frobForm (A.curvature i x ![d p, d q]) (A.curvature i x ![d r, d s]) := by
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) := inferInstanceAs (FiniteDimensional ℝ (Space 4))
  let e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) x)
  have hcard : Fintype.card (Fin 4) = finrank ℝ (TangentSpace (𝓡 4) x) := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm
  have key : ∀ k : {k // x ∈ P.baseSet k},
      2⁻¹ * ∑ a, ∑ b, ∑ p, ∑ q, ‖A.curvature k.1 x ![e a, e b] p q‖ ^ 2 =
        2⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, G p r * G q s *
          frobForm (A.curvature i x ![d p, d q]) (A.curvature i x ![d r, d s]) := fun k => by
    simp only [← frobForm_self, A.frobForm_curvature_change hi k.2]
    exact congrArg _ (sum_orthonormal_eq_sum_gram frobForm (pairMap (A.curvature i x)) e hcard
      hsymm hG)
  have : Nonempty {k // x ∈ P.baseSet k} := ⟨⟨i, hi⟩⟩
  exact (iSup_congr key).trans ciSup_const

/-- **The density is continuous.** -/
theorem continuous_curvatureDensity : Continuous (A.curvatureDensity g) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨i, hi⟩ := P.exists_mem x₀
  set e := chartAt (Space 4) x₀ with he'
  have he : IsSmoothChart e := isSmoothChart_chartAt x₀
  set S := e.source ∩ P.baseSet i
  have hSo : IsOpen S := e.open_source.inter (P.isOpen_baseSet i)
  refine ContinuousOn.continuousAt ?_ (hSo.mem_nhds ⟨mem_chart_source _ x₀, hi⟩)
  set W := e.target ∩ e.symm ⁻¹' P.baseSet i
  have hW : IsOpen W := e.isOpen_inter_preimage_symm (P.isOpen_baseSet i)
  have hmaps : MapsTo e S W := fun y hy => ⟨e.map_source hy.1, by simpa [e.left_inv hy.1] using hy.2⟩
  have hF : ∀ p q, ContinuousOn (coordTwoForm e (A.curvature i) p q) W := fun p q =>
    ((contDiffOn_formCurv (a := coordForm e (A.form i)) hW
      (contDiffOn_coordForm he A i) p q).congr fun z hz =>
        coordTwoForm_curvature he A i p q hz.1 hz.2).continuousOn
  have hGram : ContinuousOn (fun z => gram g e z) W :=
    continuousOn_pi.2 fun p => continuousOn_pi.2 fun q =>
      ((he.contDiffOn_gram g p q).mono inter_subset_left).continuousOn
  have hinv : ContinuousOn (fun z => (gram g e z)⁻¹) W := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := Inv.inv)
      (continuousAt_matrix_inv (gram g e z) (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (he.posDef_gram g hz.1).det_pos.ne')) (hGram z hz)
  have hG : ∀ p q, ContinuousOn (fun z => (gram g e z)⁻¹ p q) W := fun p q =>
    continuousOn_pi.1 (continuousOn_pi.1 hinv p) q
  let Φ : Space 4 → ℝ := fun z => 2⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s,
    (gram g e z)⁻¹ p r * (gram g e z)⁻¹ q s *
      frobForm (coordTwoForm e (A.curvature i) p q z) (coordTwoForm e (A.curvature i) r s z)
  have hfrob : Continuous fun XY : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
      frobForm XY.1 XY.2 := by
    show Continuous fun XY : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
      (Matrix.trace (star XY.1 * XY.2)).re
    fun_prop
  have hterm : ∀ p q r s, ContinuousOn (fun z => (gram g e z)⁻¹ p r * (gram g e z)⁻¹ q s *
      frobForm (coordTwoForm e (A.curvature i) p q z) (coordTwoForm e (A.curvature i) r s z)) W :=
    fun p q r s => by
      have h1 := hfrob.comp_continuousOn ((hF p q).prodMk (hF r s))
      exact ((hG p r).mul (hG q s)).mul h1
  have hΦ : ContinuousOn Φ W := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_finsetSum _ fun p _ => ?_
    refine continuousOn_finsetSum _ fun q _ => ?_
    refine continuousOn_finsetSum _ fun r _ => ?_
    refine continuousOn_finsetSum _ fun s _ => ?_
    exact hterm p q r s
  refine (hΦ.comp (e.continuousOn.mono inter_subset_left) hmaps).congr fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ : ∃ z, z ∈ W ∧ e.symm z = y := ⟨e y, hmaps hy, e.left_inv hy.1⟩
  obtain ⟨B, hB⟩ := he.exists_frame_basis hz.1
  have hpos := he.posDef_gram g hz.1
  simp only [Function.comp_apply, e.right_inv hz.1]
  rw [A.curvatureDensity_eq_sum_gram g hz.2 B (G := fun p q => (gram g e z)⁻¹ p q)
    (fun p q => by simpa using (hpos.inv.isHermitian.apply q p))
    (fun p r => by
      simp only [hB]
      show ((gram g e z)⁻¹ * gram g e z) p r = _
      rw [Matrix.nonsing_inv_mul _ hpos.det_pos.ne'.isUnit, Matrix.one_apply])]
  simp only [hB]
  rfl

end Gauge.MatrixBundle.Connection

end
