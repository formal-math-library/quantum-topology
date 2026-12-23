/-
Flat connections over flat three-manifolds with odd tori are non-degenerate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.TorusFlow

/-!
# Flat connections on slices with odd tori

Over a flat three-manifold the kernel of the Hessian at a flat connection consists of parallel
pairs.  If the bundle is odd over the orbits of a flow along two parallel vector fields, then there
are none.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasOddOrbits.isRegular`: the Chern-Simons function
  without perturbation is regular.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 3}

/-- The section of a pair. -/
private def firstPart : pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] ℍ[ℝ] :=
  (WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).toLinearMap ∘ₗ Submodule.subtype _

/-- A component of the form of a pair. -/
private def formPart (m : Fin 3) : pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] ℍ[ℝ] :=
  PiLp.projₗ 2 (fun _ : Fin 3 => ℍ[ℝ]) m ∘ₗ
    (WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).toLinearMap ∘ₗ Submodule.subtype _

private theorem eq_zero_of_parts {p : pairsIn imaginary (valuesIn 3 imaginary)}
    (h : firstPart p = 0) (h' : ∀ m, formPart m p = 0) : p = 0 :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h (PiLp.ext h')))

omit [BoundarylessManifold I N] in
private theorem isParallel_firstPart (F : QuaternionBundle T) :
    IsParallel F.imaginaryPairs F.toMetricBundle firstPart :=
  isParallel_fstL.comp (MetricBundle.isParallel_subtype _)

omit [BoundarylessManifold I N] in
private theorem isParallel_formPart (hT : T.IsParallel) (F : QuaternionBundle T) (m : Fin 3) :
    IsParallel F.imaginaryPairs F.toMetricBundle (formPart m) :=
  (hT.isParallel_proj F.toMetricBundle m).comp
    (isParallel_sndL.comp (MetricBundle.isParallel_subtype _))

/-- Over a flat manifold the pairs with values in a flat bundle have no curvature. -/
private theorem curvatureMap_imaginaryPairs (hT : T.IsParallel) {F : QuaternionBundle T}
    (hF : ∀ i j x p, F.curvatureMap i j x p = 0) (i j : Fin 3) (x : N)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    F.imaginaryPairs.curvatureMap i j x p = 0 :=
  eq_zero_of_parts (((isParallel_firstPart F).curvatureMap i j x p).symm.trans (hF i j x _))
    fun m => ((isParallel_formPart hT F m).curvatureMap i j x p).symm.trans (hF i j x _)

end Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {i j : Fin 3} {ℓ ℓ' : ℝ} {θ : ℝ × ℝ → N → N}

/-- **Flat connections are non-degenerate** if the bundle is odd over the orbits of a flow along two
parallel vector fields. -/
theorem QuaternionBundle.HasOddOrbits.isRegular (h : F.HasOddOrbits i j ℓ ℓ' θ) :
    (0 : SliceTerm F).IsRegular := by
  intro A hA u hu
  have h0 (a b : Fin 3) (x : N) : F.curvature A a b x = 0 := norm_le_zero_iff.1 <| by
    refine ((0 : SliceTerm F).norm_curvature_le hA.1 a b x).trans ?_
    rw [((0 : SliceTerm F).isCritical_iff.1 hA).2, norm_zero, zero_add]
    show ((0 + 0 : ℝ≥0) : ℝ) ≤ 0
    simp
  set F' := F.recentre hA.1.1
  have hF' (a b x p) : F'.curvatureMap a b x p = 0 := by
    rw [QuaternionBundle.curvatureMap_recentre, h0, Ring.lie_def, zero_mul, mul_zero, sub_zero]
  have h4 : F'.imaginaryPairs.IsSmooth u :=
    (QuaternionBundle.isSmooth_imaginaryPairs_recentre hA.1.1).2 u.isSmooth
  have h5 (x : N) : ∑ m, pairSymbol m (F'.imaginaryPairs.deriv m u x) = 0 := by
    have h6 : (0 : SliceTerm F).hessian hA.1 = F.hessian hA.1.1 :=
      add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
    rw [h6] at hu
    exact (QuaternionBundle.hessian_recentre hA.1.1 u x).symm.trans
      (congrArg (fun v : SmoothSection F.imaginaryPairs => v x) hu)
  have h6 := F'.isParallelSymbol_imaginaryPairs.integral_norm_sq isDiracSymbol_pairSymbol h4
    (HasCompactSupport.of_compactSpace _)
  have h7 (x : N) : F'.imaginaryPairs.gradient u x = 0 := by
    have h8 : ∫ x, ‖F'.imaginaryPairs.gradient u x‖ ^ 2 ∂T.volume = 0 := by
      simp only [F'.imaginaryPairs.extDeriv_gradient (h4.isSmoothAt _),
        curvatureMap_imaginaryPairs h.isParallel hF', map_zero, Finset.sum_const_zero,
        inner_zero_right, integral_zero, zero_div, sub_zero] at h6
      rw [← h6]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      exact (congrArg (‖·‖ ^ 2) (h5 x)).trans (by simp)
    have h9 := (MetricBundle.isSmooth_gradient h4).continuous_norm.pow 2
    have h10 := (h9.ae_eq_iff_eq T.volume continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
        (h9.integrable_of_hasCompactSupport (.of_compactSpace _))).1 h8)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (congrFun h10 x))
  have h8 {L : pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] ℍ[ℝ]}
      (hL : IsParallel F'.imaginaryPairs F'.toMetricBundle L) (hL' : ∀ p, (L p).re = 0) (x : N) :
      L (u x) = 0 := by
    have h9 (m : Fin 3) (x : N) : F.covForm A (fun x => L (u x)) x m = 0 := by
      rw [F.covForm_apply, ← QuaternionBundle.deriv_recentre hA.1.1, hL.deriv (h4.isDiffAt x),
        show F'.imaginaryPairs.deriv m u x = 0 from
          congrArg (fun a : PiLp 2 fun _ => _ => a m) (h7 x), map_zero]
    have h10 : F.IsSmooth fun x => L (u x) := hL.isSmooth h4
    have h11 (m : Fin 3) (x : N) : F.covForm A 0 x m = 0 := by
      have h12 := congrFun (F.covForm_smul A h10 0) x
      simp only [zero_smul] at h12
      exact congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a m) h12
    refine congrFun (h.eq_zero (δ := 0) hA.1 (fun x => by rw [h0, norm_zero]) (by simp) h10
      MetricBundle.isSmooth_zero (fun x => hL' _) (fun _ => rfl) (fun x => ?_) fun x => ?_).1 x
    · rw [h9, h11, neg_zero]
    · rw [h9, h11]
  exact DFunLike.ext _ _ fun x => eq_zero_of_parts (h8 (isParallel_firstPart F') (fun p => p.2.1) x)
    fun m => h8 (isParallel_formPart h.isParallel F' m) (fun p => p.2.2 m) x

end FurtherProofs.InstantonKnot
