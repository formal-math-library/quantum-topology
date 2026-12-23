/-
Changes of the times on a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch

/-!
# Longer cylinders over orbifolds

A cylinder over an orbifold whose lines of the time are made longer is a cylinder for another time.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isIdentification_changeTime`: a change of the times
  identifies the bundles.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.InstantonKnot (changeTime)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n} {f : ℝ ≃ₜ ℝ}

/-- A change of the times lifts to the cylinder over the manifold. -/
theorem OrbifoldSpace.isLift_changeTime (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f.symm)
    (p : ℝ × N) : OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I)
      (changeTime N f) p (changeTime (Cover I N) f) where
  contMDiffOn := (hf.contMDiff.prodMap contMDiff_id).contMDiffOn
  contMDiffOn_symm := (hf'.contMDiff.prodMap contMDiff_id).contMDiffOn
  lift_mem_source := mem_univ _
  apply_lift := rfl
  proj_mem_source _ := mem_univ _
  proj_apply _ := rfl
  mem_regular_iff _ := Iff.rfl

/-- **Bundles** over a cylinder which is made longer. -/
theorem MetricBundle.isIdentification_changeTime [I.Boundaryless] {G : T.cylinder.Stretch}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (F : MetricBundle T V) (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f.symm)
    (h0 : ∀ t, _root_.deriv f t ≠ 0)
    (hG : ∀ p, G.toFun p = 1 + ((_root_.deriv f p.1)⁻¹ - 1) • Matrix.single 0 0 1) :
    (F.cylinder.stretch G).IsIdentification F.cylinder (changeTime N f) := fun p _ =>
  ⟨_, .of_cover (isLift_changeTime hf hf' p)
    (InstantonKnot.MetricBundle.isIdentification_changeTime (G := G.cover) hf hf' h0
      (fun q => hG (q.1, proj q.2)) F.cover)⟩

end FurtherProofs.Orbifold
