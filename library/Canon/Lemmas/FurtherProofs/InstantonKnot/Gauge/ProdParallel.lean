/-
Parallel maps to and from the sum of two bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prod

/-!
# Parallel maps and sums

The projections of the sum of two metric bundles to its parts are parallel, and so is a map to the
sum if its parts are.

## Main results

* `FurtherProofs.InstantonKnot.isParallel_fstL`, `FurtherProofs.InstantonKnot.isParallel_sndL`:
  the projections.
* `FurtherProofs.InstantonKnot.IsParallel.toLp_prod`: maps to a sum.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}

theorem IsParallel.sub {L L' : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (hL' : IsParallel F F' L') :
    IsParallel F F' (L - L') where
  turn hk p := by simp only [LinearMap.sub_apply, map_sub, hL.turn hk, hL'.turn hk]
  form hk i p := by simp only [LinearMap.sub_apply, map_sub, hL.form hk, hL'.form hk]

variable [FiniteDimensional ℝ V']

theorem isParallel_fstL : IsParallel (F.prod F') F (WithLp.fstL 2 ℝ V V').toLinearMap where
  turn _ _ := rfl
  form _ _ _ := rfl

theorem isParallel_sndL : IsParallel (F.prod F') F' (WithLp.sndL 2 ℝ V V').toLinearMap where
  turn _ _ := rfl
  form _ _ _ := rfl

/-- **Maps to a sum** are parallel if their parts are. -/
theorem IsParallel.toLp_prod {L : V'' →ₗ[ℝ] V} {L' : V'' →ₗ[ℝ] V'} (hL : IsParallel F'' F L)
    (hL' : IsParallel F'' F' L') : IsParallel F'' (F.prod F')
      ((WithLp.linearEquiv 2 ℝ (V × V')).symm.toLinearMap ∘ₗ L.prod L') where
  turn hk p := WithLp.ofLp_injective 2 (Prod.ext (hL.turn hk p) (hL'.turn hk p))
  form hk i p := WithLp.ofLp_injective 2 (Prod.ext (hL.form hk i p) (hL'.form hk i p))

end FurtherProofs.InstantonKnot
