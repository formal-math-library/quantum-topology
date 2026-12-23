/-
Elements of the cokernel over the product of a surface and a flat plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor

/-!
# Elements of the cokernel

On a four-manifold which is locally the product of a surface and a flat plane, two components of an
element of the cokernel of the deformation operator of an anti-self-dual connection are harmonic, so
parallel, and the other two are a harmonic pair along the plane.  An element which vanishes on an
open set is zero.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.eq_zero_of_isOpen`: unique continuation.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.deriv_apply_eq_zero`: the parallel
  components.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.deriv_two_eq`: the harmonic pair.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace} {w : M → FormSpace}
  (hw : F.values.IsSmooth w)
include hw

/-- **Elements of the cokernel which vanish on an open set** are zero. -/
theorem QuaternionBundle.eq_zero_of_isOpen [PreconnectedSpace M] (hA : F.IsConnection A)
    (h0 : ∀ x, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      ((F.recentre hA.1).values.deriv i w x) = 0) {O : Set M} (hO : IsOpen O) (hne : O.Nonempty)
    (h : ∀ x ∈ O, w x = 0) : w = 0 := by
  set G := F.recentre hA.1
  have h1 : G.values.IsLocalJet w (G.values.gradient w) := MetricBundle.IsSmooth.isLocalJet hw
  have h2 := h1.ae_eq_zero isDiracSymbol_valueSymbol.adjoint
    G.isParallelSymbol_valueSymbol.adjoint isOpen_univ isPreconnected_univ (B := 0)
    (fun k p => by simpa using contMDiffOn_const) (ae_of_all _ fun x _ => by simpa using h0 x)
    hO (by simpa using hne) (ae_of_all _ h)
  have h3 := hw.continuous_norm.ae_eq_iff_eq T.volume continuous_const |>.1
    (h2.mono fun x hx => norm_eq_zero.2 (hx (mem_univ x)))
  exact funext fun x => norm_eq_zero.1 (congrFun h3 x)

namespace MetricFrame.HasPlaneFactor

variable {κ : M → ℝ} (hT : T.HasPlaneFactor κ) (hA : F.IsSolution 0 A)
  (h0 : ∀ x, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
    ((F.recentre hA.isConnection.1).values.deriv i w x) = 0) {τ : M → ℝ}
  (hτ : IsExhaustion T.frame τ) (hw2 : MemLp w 2 T.volume)
include hT hA h0 hτ hw2

/-- **The first two components** of the elements of the cokernel are harmonic, so parallel. -/
theorem deriv_apply_eq_zero (i : Fin 4) (x : M) :
    (F.recentre hA.isConnection.1).values.deriv i w x 0 = 0 ∧
      (F.recentre hA.isConnection.1).values.deriv i w x 1 = 0 := by
  set G := F.recentre hA.isConnection.1
  have key {k : Fin 4}
      (hL : IsParallel G.values G.toMetricBundle (PiLp.projₗ 2 (fun _ : Fin 4 => ℍ[ℝ]) k))
      (hk : ∀ x, (WithLp.toLp 2 ![0, 0, w x 2, w x 3] : FormSpace) k = 0) :
      G.values.deriv i w x k = 0 := by
    have h1 (x : M) (i : Fin 4) : G.deriv i (fun y => w y k) x = G.values.deriv i w x k :=
      hL.deriv (hw.isDiffAt x) i
    have h2 : G.gradient (fun y => w y k) = fun y =>
        mapForm 4 (PiLp.projₗ 2 (fun _ : Fin 4 => ℍ[ℝ]) k) (G.values.gradient w y) :=
      funext fun y => PiLp.ext fun i => h1 y i
    have h3 := MetricBundle.gradient_eq_zero_of_inner_divergence hτ
      (f := fun y => w y k) (F := G.toMetricBundle) (hL.isSmooth hw)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp_memLp' hw2) fun y => by
        rw [h2, hL.divergence ((MetricBundle.isSmooth_gradient (F := G.values) hw).isDiffAt y),
          hT.divergence_gradient hA hw h0, map_smul]
        refine (inner_zero_right (𝕜 := ℝ) (w y k)).symm.le.trans_eq (congrArg _ ?_)
        exact ((congrArg (κ y • ·) (hk y)).trans (smul_zero _)).symm
    exact (h1 x i).symm.trans (congrArg (fun a : FormSpace => a i) (congrFun h3 x))
  exact ⟨key G.isParallel_values_proj fun _ => rfl,
    key (hT.isParallel_values_proj_one _) fun _ => rfl⟩

/-- **The last two components** of the elements of the cokernel are a harmonic pair along the
plane. -/
theorem deriv_two_eq (x : M) : (F.recentre hA.isConnection.1).values.deriv 2 w x 2 =
      -(F.recentre hA.isConnection.1).values.deriv 3 w x 3 ∧
    (F.recentre hA.isConnection.1).values.deriv 3 w x 2 =
      (F.recentre hA.isConnection.1).values.deriv 2 w x 3 := by
  have hpar (i : Fin 4) := hT.deriv_apply_eq_zero hw hA h0 hτ hw2 i x
  have h1 := sum_adjoint_valueSymbol_eq_zero_iff.1 (neg_eq_zero.1
    ((Finset.sum_neg_distrib _).symm.trans (h0 x)))
  set G := F.recentre hA.isConnection.1
  have h2 : 0 = G.values.deriv 2 w x 2 + G.values.deriv 3 w x 3 := by
    simpa [valueSymbol_apply, symbolMatrix, Fin.sum_univ_succ, hpar] using
      congrArg (fun a : FormSpace => a 0) h1
  have h3 : 0 = G.values.deriv 2 w x 3 + -G.values.deriv 3 w x 2 := by
    simpa [valueSymbol_apply, symbolMatrix, Fin.sum_univ_succ, hpar] using
      congrArg (fun a : FormSpace => a 1) h1
  exact ⟨eq_neg_of_add_eq_zero_left h2.symm, (add_neg_eq_zero.1 h3.symm).symm⟩

end MetricFrame.HasPlaneFactor

end FurtherProofs.InstantonKnot
