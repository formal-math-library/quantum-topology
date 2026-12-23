/-
The inner product of one-forms with values in the adjoint bundle.
-/
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Calculus

/-!
# The inner product of one-forms

The inner product of the quaternions of two one-forms in the orthonormal frame is a quarter of that
of the one-forms in a chart, for the metric and the inner product of skew maps.

## Main results

* `FurtherProofs.InstantonKnot.Official.inner_spinValue`: skew maps.
* `FurtherProofs.InstantonKnot.Official.inner_toForm`: one-forms.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- The inner product of the quaternions of two skew maps. -/
theorem inner_spinValue {a b : End3} (ha : star a = -a) (hb : star b = -b) :
    ⟪spinValue a, spinValue b⟫ = innerEnd a b / 4 := by
  have h (a : End3) (ha : star a = -a) (k l : Fin 3) :
      a (EuclideanSpace.single k 1) l = -a (EuclideanSpace.single l 1) k := by
    have h1 := ContinuousLinearMap.adjoint_inner_left a (EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single l (1 : ℝ))
    rw [← ContinuousLinearMap.star_eq_adjoint, ha] at h1
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, eq_comm] using h1
  have h0 (a : End3) (ha : star a = -a) (k : Fin 3) : a (EuclideanSpace.single k 1) k = 0 := by
    linarith [h a ha k k]
  rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  simp only [innerEnd, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    h0 a ha, h0 b hb, spinValue, h a ha 1 0, h b hb 1 0, h a ha 2 1, h b hb 2 1, h a ha 0 2,
    h b hb 0 2]
  ring

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B a b : FrameOneForm A} {i : A.Index} {p : M} {x : Coord n}

/-- **The frame is orthonormal** in every chart. -/
theorem sum_coordinates_frame (hp : p ∈ A.chart i '' A.domain i) (μ ν : Fin n) :
    ∑ j, coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) μ *
      coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) ν =
        (g.gram i (inv A i p))⁻¹ μ ν := by
  obtain ⟨R, hR, h⟩ := exists_turn_chartFrame (I := I) g ho hA (baseChart (I := I) g ho hA p) i
    (mem_baseChart g ho hA p) hp
  set r := root g i (inv A i p)
  have h1 (j μ : Fin n) : coordinates A i p
      ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) μ = (r * Rᵀ) μ j := by
    have h2 : (frameCover (I := I) g ho hA).toMetricFrame.frame j p =
      ∑ k, R j k • chartFrame (I := I) g i k p := h j
    rw [h2, map_sum, Matrix.mul_apply]
    simp only [map_smul, coordinates_chartFrame g (hA i) hp]
    simp [column, r, mul_comm]
  have h2 : r * Rᵀ * (r * Rᵀ)ᵀ = r * rᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hR.1, Matrix.one_mul]
  simp only [h1]
  rw [inv_gram_apply g (inv_spec hp).1]
  exact congrFun (congrFun h2 μ) ν

/-- **The inner product of one-forms** in a chart. -/
theorem inner_toForm (hB : P.IsConnection B) (ha : P.IsOneForm a) (hb : P.IsOneForm b)
    (hx : x ∈ A.domain i) : ⟪toForm (I := I) g ho hA a (A.chart i x),
      toForm (I := I) g ho hA b (A.chart i x)⟫ =
        (∑ μ, ∑ ν, (g.gram i x)⁻¹ μ ν * innerEnd (a i x μ) (b i x ν)) / 4 := by
  set p := A.chart i x
  have hp : p ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
  have hpx : inv A i p = x := inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx
  have hs {b : FrameOneForm A} (hb : P.IsOneForm b) (v : TangentSpace I p) :
      star (formValue b i p v) = -formValue b i p v := by
    rw [formValue_apply, star_sum_end3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [star_smul_end3, hb.2.2.1, smul_neg]
  have h1 (j : Fin n) : ⟪toForm (I := I) g ho hA a p j, toForm (I := I) g ho hA b p j⟫ =
      innerEnd (formValue a i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p))
        (formValue b i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p)) / 4 := by
    rw [← inner_spinValue (hs ha _) (hs hb _), ← chartTurn_toForm g ho hA hB ha hp,
      ← chartTurn_toForm g ho hA hB hb hp, LinearIsometryEquiv.inner_map_map]
  have h2 (μ ν : Fin n) := sum_coordinates_frame (I := I) g ho hA hp μ ν
  rw [hpx] at h2
  rw [PiLp.inner_apply]
  simp only [h1, ← Finset.sum_div, formValue_apply, innerEnd_sum_left, innerEnd_sum_right,
    innerEnd_smul_left, innerEnd_smul_right, hpx, ← h2, Finset.sum_mul, Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun j _ => by ring

end FurtherProofs.InstantonKnot.Official
