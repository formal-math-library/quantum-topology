/-
The size of one-forms in the charts and in the orthonormal frame.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.InnerProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear

/-!
# The size of one-forms

The metric and a norm of skew maps give the size of a one-form in a chart: its largest value on
vectors of length at most one.  It is bounded by the norm of the quaternions of the one-form in the
orthonormal frame.

## Main results

* `FurtherProofs.InstantonKnot.Official.norm_sum_smul_le`: the bound.
* `FurtherProofs.InstantonKnot.Official.toForm_ofForm_sub`: the difference of two connections.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B b : FrameOneForm A} {i : A.Index} {x : Coord n}

/-- The value of a one-form on a vector of norm at most one is bounded by the norm of the form. -/
theorem norm_sum_smul_le (hB : P.IsConnection B) (hb : P.IsOneForm b) (hx : x ∈ A.domain i)
    {c : Coord n} (hc : ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1) :
    ‖∑ μ, c μ • b i x μ‖ ≤ n * ‖skewOf‖ * ‖toForm (I := I) g ho hA b (A.chart i x)‖ := by
  set p := A.chart i x
  have hp : p ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
  have hpx : inv A i p = x := inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx
  set G := g.gram i x
  let e (j μ : Fin n) : ℝ :=
    coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) μ
  have h1 (μ ν : Fin n) : ∑ j, e j μ * e j ν = G⁻¹ μ ν := by
    have h := sum_coordinates_frame (I := I) g ho hA hp μ ν
    rwa [hpx] at h
  have hG : G.det ≠ 0 := (g.posDef_gram i x hx).det_pos.ne'
  let u := G *ᵥ WithLp.ofLp c
  let w (j : Fin n) : ℝ := ∑ μ, e j μ * u μ
  have h2 (ν : Fin n) : ∑ j, w j * e j ν = c ν := by
    have h : (G⁻¹ *ᵥ u) ν = c ν := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG),
        Matrix.one_mulVec]
    rw [← h, Matrix.mulVec, dotProduct]
    simp only [w, Finset.sum_mul, ← h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j, w j ^ 2 ≤ 1 := by
    refine le_of_eq_of_le ?_ hc
    calc ∑ j, w j ^ 2 = ∑ j, ∑ ν, w j * e j ν * u ν := Finset.sum_congr rfl fun j _ => by
            rw [sq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ ν, c ν * u ν := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ν _ => by rw [← Finset.sum_mul, h2]
      _ = _ := Finset.sum_congr rfl fun μ _ => by
            show c μ * ∑ ν, G μ ν * c ν = _
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ν _ => by ring
  have h4 (j : Fin n) : |w j| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 <| by
    rw [← sq]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ j)).trans h3
  have h5 : ∑ μ, c μ • b i x μ = ∑ j, w j • formValue b i p
      ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) := by
    simp only [formValue_apply, hpx, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => by rw [← Finset.sum_smul, h2]
  have h6 (j : Fin n) : ‖formValue b i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p)‖ ≤
      ‖skewOf‖ * ‖toForm (I := I) g ho hA b p‖ := by
    rw [← skewOf_spinValue (star_formValue hb.2.2.1 i _ _), ← chartTurn_toForm g ho hA hB hb hp]
    refine (skewOf.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((chartTurn (I := I) g ho hA P i p).norm_map _).trans_le (PiLp.norm_apply_le _ j)
  rw [h5]
  refine (norm_sum_le_of_le _ fun j _ => ?_).trans_eq (b := ∑ _ : Fin n, ‖skewOf‖ *
    ‖toForm (I := I) g ho hA b p‖) (by simp [mul_assoc])
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h4 j)).trans (h6 j)

/-- The difference of two connections as a function. -/
theorem toForm_ofForm_sub (P : BifoldBundle A) (B : FrameOneForm A)
    {a a' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : ∀ p j, (a p j).re = 0)
    (ha' : ∀ p j, (a' p j).re = 0) : toForm (I := I) g ho hA (B + ofForm (I := I) g ho hA P a -
      (B + ofForm (I := I) g ho hA P a')) = a - a' := by
  rw [add_sub_add_left_eq_sub, toForm_sub, toForm_ofForm _ _ _ _ ha, toForm_ofForm _ _ _ _ ha']

end FurtherProofs.InstantonKnot.Official
