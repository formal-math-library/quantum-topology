/-
The sum of two bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv

/-!
# The sum of two bundles over an orbifold

Pairs of sections of two metric bundles are the sections of their sum.  They are smooth if both
parts are, and are differentiated part by part.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.prod`: the sum.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_prod`: smooth sections.
* `FurtherProofs.Orbifold.MetricBundle.deriv_prod`: their derivatives.
* `FurtherProofs.Orbifold.isParallel_fstL`, `FurtherProofs.Orbifold.isParallel_sndL`: the
  projections are parallel.
-/

open scoped Manifold ContDiff
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

namespace MetricBundle

/-- **The sum of two bundles.** -/
def prod (F : MetricBundle T V) (F' : MetricBundle T V') : MetricBundle T (WithLp 2 (V × V')) where
  cover := F.cover.prod F'.cover
  turn_carry h hk := congrArg₂ (LinearIsometryEquiv.withLpProdCongr 2) (F.turn_carry h hk)
    (F'.turn_carry h hk)
  form_carry i h hk := congrArg₂
    (fun (L : V →ₗ[ℝ] V) (L' : V' →ₗ[ℝ] V') => (L.prodMap L').withLpMap 2)
    (F.form_carry i h hk) (F'.form_carry i h hk)

variable {F : MetricBundle T V} {F' : MetricBundle T V'} {f : X → WithLp 2 (V × V')} {x : X}

theorem isSmooth_prod :
    (F.prod F').IsSmooth f ↔ F.IsSmooth (fun x => (f x).fst) ∧ F'.IsSmooth fun x => (f x).snd :=
  InstantonKnot.MetricBundle.isSmooth_prod

theorem isDiffAt_prod : (F.prod F').IsDiffAt f x ↔
    F.IsDiffAt (fun x => (f x).fst) x ∧ F'.IsDiffAt (fun x => (f x).snd) x :=
  ⟨fun h => ⟨(WithLp.fstL 2 ℝ V V').contDiff.comp_contMDiffAt h,
    (WithLp.sndL 2 ℝ V V').contDiff.comp_contMDiffAt h⟩,
    fun h => (WithLp.prodContinuousLinearEquiv 2 ℝ V V').symm.contDiff.comp_contMDiffAt
      (ContMDiffAt.prodMk_space h.1 h.2)⟩

/-- **The derivative of a pair of sections.** -/
theorem deriv_prod (hf : (F.prod F').IsDiffAt f x) (i : Fin n) : (F.prod F').deriv i f x =
    toLp 2 (F.deriv i (fun y => (f y).fst) x, F'.deriv i (fun y => (f y).snd) x) :=
  InstantonKnot.MetricBundle.deriv_prod hf.lift i

end MetricBundle

variable {F : MetricBundle T V} {F' : MetricBundle T V'}

theorem isParallel_fstL : IsParallel (F.prod F') F (WithLp.fstL 2 ℝ V V').toLinearMap :=
  InstantonKnot.isParallel_fstL

theorem isParallel_sndL : IsParallel (F.prod F') F' (WithLp.sndL 2 ℝ V V').toLinearMap :=
  InstantonKnot.isParallel_sndL

end FurtherProofs.Orbifold
