/-
The orbifold of all changes with copies of the slices.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Realization

/-!
# Copies of the slices

The slices of the orbifold of all changes may be replaced by copies, which have the same bundles but
other data of instanton homology.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.withSlices`
-/

open Metric Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {N : ℕ} {X : SaddleCube N} {m : ℕ}

/-- **The orbifold of all changes with copies of the slices.** -/
def SaddleCube.Realization.withSlices (R : X.Realization m) (K : (Fin N → Fin 3) → FloerSlice)
    (q : ∀ v, (K v).Space ≃ₜ (R.slice v).Space)
    (hq : ∀ v, (K v).bundle.toMetricBundle.IsIdentification (R.slice v).bundle.toMetricBundle
      (q v).toOpenPartialHomeomorph) : X.Realization m :=
  { R with
    slice := K
    homeo := fun v => (q v).trans (R.homeo v)
    isLocalDiffeomorphAt := fun v x => by
      obtain ⟨e, he⟩ := hq v x trivial
      exact he.toIsLift.isLocalDiffeomorphAt.comp (R.isLocalDiffeomorphAt v (q v x))
    isSlice := fun v => by
      obtain ⟨S, B, hB, h1⟩ := R.isSlice v
      refine ⟨S, B, hB, fun x => ⟨?_, ?_⟩⟩
      · exact MetricFrame.AgreesAt.comp (a := q v) (h1 (q v x)).1
          ((hq v).toIsIdentification.agreesAt (x := x) trivial)
      · exact MetricBundle.AgreesAt.comp (a := q v) (h1 (q v x)).2 ⟨(q v).toOpenPartialHomeomorph,
          trivial, .rfl, (hq v).toIsIdentification.isPositive, (hq v).isCovered⟩
    isStill := fun v => ((hq (pictures v)).cylinder.trans (R.isStill v)).of_eqOnSource
      ⟨by ext p; exact ⟨fun h => ⟨⟨trivial, trivial⟩, h⟩, fun h => h.2⟩, fun _ _ => rfl⟩ }

end FurtherProofs.SingularCube
