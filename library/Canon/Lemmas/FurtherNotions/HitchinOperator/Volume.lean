/-
The volume of a compact symplectic manifold.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Manifold.SymplecticGramDet
import Canon.Lemmas.MeasureTheory.ChartDetermined
import Canon.Lemmas.MeasureTheory.ChartLocallyFinite
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The volume of a compact symplectic manifold

The Liouville measure of a compact symplectic manifold is unique, finite and, wherever the manifold
is not empty, different from zero.

## Main results

* `FurtherNotions.HitchinOperator.liouvilleMeasure_eq`
* `FurtherNotions.HitchinOperator.isFiniteMeasure_of_symplecticForm`
* `FurtherNotions.HitchinOperator.measure_univ_ne_zero_of_symplecticForm`
-/

open MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The determinant of an invertible skew matrix is positive: no matrix between it and the identity
is singular. -/
theorem det_pos_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, A i j = -A j i) (h : ∀ v, A.mulVec v = 0 → v = 0) : 0 < A.det := by
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, (s • A + (1 - s) • (1 : Matrix ι ι ℝ)).det ≠ 0 := fun s hs hz => by
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv'
    have h1 : v ⬝ᵥ A.mulVec v = 0 := by
      have h2 : v ⬝ᵥ A.mulVec v = -(v ⬝ᵥ A.mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA]; ring
      linarith
    have h3 := congrArg (v ⬝ᵥ ·) hv'
    simp only [dotProduct_add, dotProduct_smul, h1, dotProduct_zero, smul_eq_mul] at h3
    rw [mul_zero, zero_add] at h3
    have h4 : s = 1 := by
      linarith [(mul_eq_zero.1 h3).resolve_right fun h5 => hv (dotProduct_self_eq_zero.1 h5)]
    rw [h4, one_smul, sub_self, zero_smul, add_zero] at hv'
    exact hv (h v hv')
  have hc : ContinuousOn (fun s : ℝ => (s • A + (1 - s) • (1 : Matrix ι ι ℝ)).det) (Icc 0 1) := by
    fun_prop
  by_contra hneg
  have h1 : (0 : ℝ) ∈ Icc ((1 : ℝ) • A + (1 - 1 : ℝ) • (1 : Matrix ι ι ℝ)).det
      ((0 : ℝ) • A + (1 - 0 : ℝ) • (1 : Matrix ι ι ℝ)).det := by
    simpa using not_lt.1 hneg
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' zero_le_one hc h1
  exact h0 s hs hz

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [IsManifold I ∞ M] in
/-- The Liouville measure is unique. -/
theorem liouvilleMeasure_eq [LindelofSpace M] (vol vol' : Manifold.LiouvilleMeasure I Ω) :
    vol.μ = vol'.μ :=
  Measure.ext_of_map_extChartAt I fun x => (vol.map_chart x).trans (vol'.map_chart x).symm

omit [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- A symplectic form is skew. -/
theorem symplecticForm_swap (σ : SymplecticForm I M) {x : M} (v w : TangentSpace I x) :
    σ.toFun x ![v, w] = -σ.toFun x ![w, v] := by
  rw [show ![v, w] = ![w, v] ∘ Equiv.swap (0 : Fin 2) 1 by funext i; fin_cases i <;> rfl]
  exact (σ.toFun x).toAlternatingMap.map_swap ![w, v] (by decide)

variable [I.Boundaryless] {σ : SymplecticForm I M} (hσ : ∀ x v w, σ.toFun x ![v, w] = Ω x v w)
  (vol : Manifold.LiouvilleMeasure I Ω)

include hσ

/-- A compact symplectic manifold has finite volume. -/
theorem isFiniteMeasure_of_symplecticForm [CompactSpace M] : IsFiniteMeasure vol.μ := by
  have : IsLocallyFiniteMeasure vol.μ := by
    refine Measure.isLocallyFiniteMeasure_of_map_extChartAt I vol.map_chart fun x => ?_
    have h := σ.continuousAt_det_mfderiv_extChartAt_symm x fun i => stdOrthonormalBasis ℝ E i
    simp only [hσ] at h
    exact ⟨ENNReal.ofReal √(_ + 1), ENNReal.ofReal_ne_top,
      (h.eventually_lt continuousAt_const (lt_add_one _)).mono fun y hy =>
        ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hy.le)⟩
  infer_instance

/-- A symplectic manifold that is not empty has volume. -/
theorem measure_univ_ne_zero_of_symplecticForm [Nonempty M] : vol.μ univ ≠ 0 := fun h0 => by
  obtain ⟨x⟩ := ‹Nonempty M›
  let b := stdOrthonormalBasis ℝ E
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x)
  let B : E →L[ℝ] E →L[ℝ] ℝ := Ω ((extChartAt I x).symm (extChartAt I x x))
  have hL : Function.Bijective L := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (mem_extChartAt_target x)
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    exact h.bijective
  have hskew : ∀ v w, B v w = -B w v := fun v w =>
    (hσ _ v w).symm.trans ((symplecticForm_swap σ v w).trans (congrArg Neg.neg (hσ _ w v)))
  have hdet : 0 < (Matrix.of fun i j => B (L (b i)) (L (b j))).det := by
    refine det_pos_of_skew (fun i j => hskew _ _) fun v hv => ?_
    have h1 : L (∑ j, v j • b j) = 0 := σ.nondegenerate _ _ fun w => by
      obtain ⟨u, rfl⟩ := hL.2 w
      refine (hσ _ _ _).trans ((hskew _ _).trans (neg_eq_zero.2 ?_))
      have h2 : ∀ i, B (L (b i)) (L (∑ j, v j • b j)) = 0 := fun i => by
        have h3 := congrFun hv i
        simpa [Matrix.mulVec, dotProduct, map_sum, mul_comm] using h3
      conv_lhs => rw [← b.sum_repr u]
      generalize L (∑ j, v j • b j) = z at h2 ⊢
      simp [map_sum, h2]
    have h4 := hL.1 (h1.trans (map_zero L).symm)
    exact funext (Fintype.linearIndependent_iff.1 b.toBasis.linearIndependent v (by simpa using h4))
  have hc := σ.continuousAt_det_mfderiv_extChartAt_symm x fun i => b i
  simp only [hσ] at hc
  obtain ⟨U, hU, hUo, hUx⟩ := eventually_nhds_iff.1
    ((hc.eventually_const_lt (half_lt_self hdet)).and
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))
  have h1 := congrArg (fun μ : Measure E => μ U) (vol.map_chart x)
  rw [Measure.measure_univ_eq_zero.1 h0, Measure.restrict_zero, Measure.map_zero] at h1
  simp only [Measure.coe_zero, Pi.zero_apply, withDensity_apply _ hUo.measurableSet,
    Measure.restrict_restrict hUo.measurableSet] at h1
  have h2 : U ∩ (extChartAt I x).target = U := inter_eq_left.2 fun y hy => (hU y hy).2
  erw [h2] at h1
  refine ((ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (half_pos hdet))).ne'
    (hUo.measure_pos volume ⟨_, hUx⟩).ne').trans_le ?_).ne h1
  rw [← setLIntegral_const]
  exact setLIntegral_mono' hUo.measurableSet fun y hy =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hU y hy).1.le)

end FurtherNotions.HitchinOperator

end
