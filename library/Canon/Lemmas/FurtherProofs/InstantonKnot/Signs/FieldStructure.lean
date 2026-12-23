/-
The complex structure of the official signs for forms over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairQuaternion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexHessian

/-!
# The complex structure of the official signs

The official signs of trajectories use the complex structure of a unit vector field.  On the forms
over the cylinder it is the complex structure of a one-form of length one.

## Main definition

* `FurtherProofs.InstantonKnot.FloerSlice.unitForm N`: the one-form.

## Main results

* `FurtherProofs.InstantonKnot.Official.isSmooth_fieldValue`: the components of a unit vector
  field are a smooth one-form.
* `FurtherProofs.InstantonKnot.FloerSlice.sections_unitForm`: the complex structure on pairs.
-/

open scoped ContDiff Quaternion
open Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.ConvexCharts
open InstantonFloer.Admissible (UnitField)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem fieldMap_neg (v : Fin 3 → ℝ)
    (p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    fieldMap (fun j => -v j) p = -fieldMap v p := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · change -∑ j, -v j • p.snd j = - -∑ j, v j • p.snd j
    simp
  · change -v i • p.fst + (-v (i + 1) • p.snd (i + 2) - -v (i + 2) • p.snd (i + 1)) =
      -(v i • p.fst + (v (i + 1) • p.snd (i + 2) - v (i + 2) • p.snd (i + 1)))
    module

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)

include hA in
/-- The product of the field with a tangent vector does not depend on the chart. -/
private theorem sum_coordinates_mul_flat {i j : A.Index} {p : M} (hi : p ∈ A.chart i '' A.domain i)
    (hj : p ∈ A.chart j '' A.domain j) (v : TangentSpace I p) :
    ∑ μ, coordinates A i p v μ * ξ.flat i (inv A i p) μ =
      ∑ μ, coordinates A j p v μ * ξ.flat j (inv A j p) μ := by
  have hψ : chartChange (wholeSection (I := I) (hA j)) i (inv A i p) = inv A j p :=
    congrArg (inv A j) (inv_spec hi).2
  have hr : inv A i p ∈ changeDomain (wholeSection (I := I) (hA j)) i :=
    ⟨(inv_spec hi).1, show A.chart i (inv A i p) ∈ _ by rw [(inv_spec hi).2]; exact hj⟩
  have h (ν : Fin 3) : coordinates A j p v ν = ∑ μ, coordinates A i p v μ *
      jacobian (chartChange (wholeSection (I := I) (hA j)) i) (inv A i p) ν μ := by
    rw [coordinates_apply (hA i) (hA j) hi hj]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (coordinates A i p v), map_sum]
    simp [jacobian]
  simp only [h, flat_jacobian ξ (isLift_chartChange (wholeSection (I := I) (hA j)) i) hr, hψ,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable [CompactSpace M]

/-- The components of the field in a gauge. -/
private theorem read_fieldValue {k : (frameCover (I := I) g ho hA).Index} {p : M}
    (hk : p ∈ A.chart k.1 '' A.domain k.1) (i : Fin 3) :
    (MetricBundle.trivial (frameCover (I := I) g ho hA).toMetricFrame ℝ).forms.read k
      (fun p => WithLp.toLp 2 (fieldValue ho hA ξ p)) p i =
        ∑ μ, column g k.1 i (inv A k.1 p) μ * ξ.flat k.1 (inv A k.1 p) μ := by
  have h1 (j : Fin 3) : fieldValue ho hA ξ p j = ∑ μ, coordinates A k.1 p
      ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) μ * ξ.flat k.1 (inv A k.1 p) μ := by
    have h : (frameCover (I := I) g ho hA).toMetricFrame.frame j p =
      chartFrame g (baseChart (I := I) g ho hA p) j p := rfl
    rw [← sum_coordinates_mul_flat hA ξ (mem_baseChart g ho hA p) hk, h,
      coordinates_chartFrame g (hA _) (mem_baseChart g ho hA p), fieldValue]
  have h2 : (frameCover (I := I) g ho hA).frame k i p = chartFrame g k.1 i p := rfl
  rw [← coordinates_chartFrame (I := I) g (hA k.1) hk, ← h2,
    (frameCover (I := I) g ho hA).frame_eq_sum hk i, map_sum]
  refine (MetricBundle.forms_turn_apply _ _ _ _ _).trans ?_
  simp only [h1, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.smul_sum]; rfl

/-- **The components of a unit vector field** are a smooth one-form. -/
theorem isSmooth_fieldValue :
    (MetricBundle.trivial (frameCover (I := I) g ho hA).toMetricFrame ℝ).forms.IsSmooth
      fun p => WithLp.toLp 2 (fieldValue (I := I) ho hA ξ p) := fun k x hx => by
  have hs := (wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)
  have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hx).1
  have hf (μ : Fin 3) : ContDiffOn ℝ ∞ (fun x => ξ.flat k.1 x μ) (A.domain k.1) :=
    ContDiffOn.sum fun ν _ => (g.contDiffOn_gram k.1 μ ν).mul
      (contDiffOn_euclidean.1 (ξ.contDiffOn_toFun k.1) ν)
  have h : ContDiffAt ℝ ∞ (fun y => WithLp.toLp 2 fun i =>
      ∑ μ, column g k.1 i y μ * ξ.flat k.1 y μ) (inv A k.1 x) :=
    (PiLp.contDiff_toLp (n := ∞)).contDiffAt.comp _ (contDiffAt_pi.2 fun i =>
      ContDiffAt.sum fun μ _ => (contDiffAt_euclidean.1
        ((contDiffOn_column g k.1 i).contDiffAt hd) μ).mul ((hf μ).contDiffAt hd))
  refine ((h.contMDiffAt.comp x hs).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(wholeSection (I := I) (hA k.1)).isOpen_baseSet.mem_nhds hx] with y hy
  exact PiLp.ext fun i => read_fieldValue ho hA ξ hy i

end Official

namespace FloerSlice

variable (N : FloerSlice)

/-- **The complex structure of the official signs**, as one for forms over the cylinder. -/
def unitForm : N.datum.UnitForm where
  toFun y := WithLp.toLp 2 fun j => -Official.fieldValue (I := 𝓡 3) N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.orientation.field y j
  isSmooth := (Official.isSmooth_fieldValue N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.orientation.field).neg
  norm_eq_one y := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, one_pow]
    simpa using Official.sum_fieldValue_sq (I := 𝓡 3) N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.orientation.field y

/-- The complex structure on pairs is the official one up to the sign. -/
theorem sections_unitForm :
    N.unitForm.sections = -Official.fieldEnd N.data.isOriented (fun i => (N.data.isPositive i).1)
      N.orientation.field N.reference.isConnection :=
  LinearMap.ext fun _ => DFunLike.ext _ _ fun _ => Subtype.ext
    ((coe_pairProduct _ _).trans (fieldMap_neg _ _))

end FloerSlice

end FurtherProofs.InstantonKnot
