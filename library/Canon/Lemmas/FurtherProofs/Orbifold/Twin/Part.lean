/-
Open parts of an orbifold over which the frame and a bundle have smooth trivialisations.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Basic

/-!
# Trivialisations over a part of an orbifold

Over an open set of regular points of an orbifold of dimension three let there be a smooth
orthonormal frame and a smooth trivialisation of a bundle.  Then connections are forms on a manifold
with a frame, and they have transports along curves.

## Main definitions

* `FurtherProofs.Orbifold.RegularPart.IsFull`: the rest of the orbifold has codimension two.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization`: the trivialisations.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.form`: a one-form over the part.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.connection`: a connection over the part.
* `FurtherProofs.Orbifold.QuaternionBundle.IsIrreducibleOver`: connections without parallel
  sections over a part.
-/

open scoped Manifold Quaternion
open TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}

/-- The points which do not belong to the open set `U` of regular points have codimension two. -/
def RegularPart.IsFull (U : Opens (RegularPart (𝓡 3) X)) : Prop :=
  IsSlight (𝓡 3) {y | ∀ h : y ∈ regular, below y h ∉ U}

/-- A trivialisation of a bundle of quaternion algebras over the open set `U` of regular points,
where the orbifold has the orthonormal frame `e`. -/
structure QuaternionBundle.Trivialization (F : QuaternionBundle T) (e : OrientedFrame o) where
  nonempty : Nonempty U
  /-- The identifications of the fibres. -/
  toFibre : U → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  /-- The rotations between the frames. -/
  matrix : U → Matrix (Fin 3) (Fin 3) ℝ
  matrix_mem (x : U) : matrix x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
  /-- The reference connection. -/
  potential : U → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]
  isBundleMap : (InstantonKnot.QuaternionBundle.trivial (.ofFrame e.isFrame)).IsBundleMap
    F.onRegular (U.openPartialHomeomorphSubtypeCoe nonempty) toFibre matrix potential

namespace QuaternionBundle.Trivialization

variable {F : QuaternionBundle T} {e : OrientedFrame o} (V : F.Trivialization e)

/-- A one-form over the part. -/
def form (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Form U := fun i x =>
  formMap (V.matrix x) (V.toFibre x).symm (a x.1.1) i

/-- A connection over the part. -/
def connection (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Form U := fun i x =>
  V.form a i x + V.potential x i

end QuaternionBundle.Trivialization

/-- The connection `a` has no parallel sections over `R` with imaginary values. -/
def QuaternionBundle.IsIrreducibleOver (F : QuaternionBundle T) (R : Set X)
    (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop :=
  ∀ f : X → ℍ[ℝ], (∀ x ∈ R, F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm a f x = 0) →
    ∀ x ∈ R, f x = 0

end FurtherProofs.Orbifold
