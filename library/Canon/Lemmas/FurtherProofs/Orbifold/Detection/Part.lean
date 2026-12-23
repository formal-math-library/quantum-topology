/-
Open parts of an orbifold over which the frame and the bundle are trivial.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# Trivial parts of an orbifold

Let the frame of an orbifold of dimension three and a bundle be trivial over an open part of the
regular part, whose complement is thin.  Connections over the orbifold are then forms on a manifold
with a frame, and they have transports along the curves in this part.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart`: the trivial part.
* `FurtherProofs.Orbifold.onPart`: a one-form over the part.
-/

open scoped Manifold Quaternion
open TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.InstantonKnot (IsThin)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}

/-- Over the open set `U` of regular points the frame of the orbifold is `e`, and the bundle is
trivial, with the connection form `A₀`.  The rest of the orbifold is thin. -/
structure QuaternionBundle.IsPart (F : QuaternionBundle T) (e : OrientedFrame o) (A₀ : Form U) :
    Prop where
  toFun_eq (i : Fin 3) (x : U) : e.toFun i x = T.onRegular.frame i x.1
  exists_gauge (x : U) : ∃ k, x.1 ∈ T.onRegular.source k ∧ ∀ z ∈ T.onRegular.source k,
    T.onRegular.turn k z = 1 ∧ (∀ q, F.onRegular.turn k z q = q) ∧
      ∃ hz : z ∈ U, ∀ i, F.onRegular.potential k i z = A₀ i ⟨z, hz⟩
  isThin : IsThin T.cover {y | ∀ h : y ∈ regular, below y h ∉ U}

variable (U) in
/-- The restriction of a one-form to the open set `U` of regular points. -/
def onPart (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Form U := fun i x => a x.1.1 i

end FurtherProofs.Orbifold
