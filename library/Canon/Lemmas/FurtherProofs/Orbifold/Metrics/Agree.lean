/-
Bundles with another metric agree with the given one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch

/-!
# Bundles with another metric

## Main result

* `FurtherProofs.Orbifold.MetricBundle.agreesAlong_stretch`
-/

open scoped Manifold
open Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} {T : MetricFrame I X n}

/-- **A bundle with another metric** agrees with the given one. -/
theorem MetricBundle.agreesAlong_stretch (F : MetricBundle T V) (G : T.Stretch) :
    (F.stretch G).AgreesAlong F (.refl X) where
  isPositive x _ := ⟨_, isLift_refl x, contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
    fun y _ => ⟨G.toFun (proj y), G.det_pos _, fun i => by
      show mfderiv I I id y ((T.stretch G).cover.frame i y) = _
      rw [mfderiv_id]
      rfl⟩⟩
  isCovered x _ := ⟨_, fun _ => .refl ℝ V, isLift_refl x,
    fun _ _ _ _ hk hl => F.cover.contMDiffAt_change hk hl, fun _ _ => rfl⟩

end FurtherProofs.Orbifold
