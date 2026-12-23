/-
The limit of the extended Hessians along a path of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FieldTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PathTerm

/-!
# The limit of the extended Hessians along a path

The extended Hessian of a perturbed Chern-Simons function differs from that at the trivial
connection by a bounded operator of `L²`.  Along a path of connections which tends uniformly to a
connection these operators tend in norm to that of the limit.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.hessian_eq_operator`: the trivial connection.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_coe_hessian_sub`: the bounded operator.
* `FurtherProofs.InstantonKnot.SliceTerm.tendsto_hessian_sub`: the limit.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology BoundedContinuousFunction
open Set Filter Manifold Module UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The extended Hessian at the trivial connection in terms of its symbol. -/
theorem QuaternionBundle.hessian_eq_operator (h0 : F.forms.IsSmooth 0) :
    F.hessian h0 = F.isParallelSymbol_imaginaryPairs.operator :=
  LinearMap.ext fun u => DFunLike.ext _ _ fun x => Subtype.ext <| by
    rw [coe_hessian, IsParallelSymbol.operator_apply, AddSubmonoidClass.coe_finsetSum,
      Pi.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
    exact Finset.sum_congr rfl fun i _ => congrArg (hessianMap i)
      (MetricBundle.coe_deriv_restrict _ i u x).symm

namespace SliceTerm

variable [MeasurableSpace N] [BorelSpace N] {S : SliceTerm F}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {α : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The difference of the Hessians at a connection and at the trivial one is bounded. -/
theorem exists_coe_hessian_sub (hα : F.IsConnection α) (h0 : F.IsConnection 0) :
    ∃ C : Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs), ∀ u : SmoothSection F.imaginaryPairs,
        C u = ((S.hessian hα - F.hessian h0.1) u : SmoothSection F.imaginaryPairs) := by
  obtain ⟨p, q, h⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  have hb (m : ℕ) : ∃ C : ℝ≥0, ∀ p : ℝ × N,
      F.forms.cylinder.orderSize m (fun p => α p.2) p ≤ C := by
    obtain ⟨C, hC⟩ := hα.1.exists_orderSize_le m
    exact ⟨C, fun p => (F.forms.orderSize_cylinder m hα.1 p).trans_le (hC p.2)⟩
  obtain ⟨B, hB⟩ := S.exists_isOrderZero_hessian h0 hα.path hb (isDirac_neg h)
  exact ⟨B 0, hB.apply_coe 0⟩

/-- **The limit of the Hessians** along a path of connections which tends to a connection. -/
theorem tendsto_hessian_sub (ha : F.IsConnectionPath a) (hα : F.IsConnection α)
    {h0 : F.forms.IsSmooth 0} {B : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    (hB : ∀ t (u : SmoothSection F.imaginaryPairs), B t (u : Completion _) =
      ((S.hessian (ha.isConnection t) - F.hessian h0) u : SmoothSection F.imaginaryPairs))
    {C : Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)} (hC : ∀ u : SmoothSection F.imaginaryPairs,
        C u = ((S.hessian hα - F.hessian h0) u : SmoothSection F.imaginaryPairs))
    {l : Filter ℝ} (hl : TendstoUniformly a α l) : Tendsto B l (𝓝 C) := by
  obtain ⟨c, hc, hS⟩ := S.exists_norm_hessian_sub_le
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.1 hl (ε / (2 * c)) (by positivity)] with t ht
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_)
    (half_lt_self hε)
  refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
  have h1 := hS (a t) α (ha.isConnection t) hα (ε / (2 * c))
    (fun x => by rw [← dist_eq_norm, dist_comm]; exact (ht x).le) u
  rw [sub_apply, hB, hC, ← Completion.coe_sub, Completion.norm_coe, Completion.norm_coe,
    LinearMap.sub_apply, LinearMap.sub_apply, sub_sub_sub_cancel_right]
  exact h1.trans_eq (by field_simp)

end SliceTerm

end FurtherProofs.InstantonKnot
