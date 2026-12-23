/-
Frames of the lift of a bundle over an open set, and connections read in them.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Frames of a lift

A bundle with `w₂` dual to a curve is lifted to `SU(2)` off the curve.  Over an open subset of a
three-manifold such a lift has a global frame, in which the connections of the bundle are forms
with values in the imaginary quaternions: connections of the trivial bundle over the open set.

## Main definitions

* `FurtherProofs.InstantonKnot.openFrame`: a frame of the manifold on an open subset.
* `FurtherProofs.InstantonKnot.LiftFrame L`: the frames of the lift `L`.
* `FurtherProofs.InstantonKnot.LiftFrame.form`, `FurtherProofs.InstantonKnot.LiftFrame.read`:
  connections and one-forms in a frame.
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace InstantonWeb InstantonFloer.Closed

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A frame on an open subset. -/
def openFrame (e : OrientedFrame o) (U : Opens M) : OrientedFrame (o.restrictOpens U) where
  toFun a x := e.toFun a (x : M)
  isFrame := by
    have h := Manifold.isLocalFrameOn_opens (S := U) e.isFrame (a := fun _ _ => (1 : ℝ))
      (fun _ => contMDiff_const) fun _ _ => one_ne_zero
    simp only [one_smul] at h
    exact h
  positive x := by
    refine Eq.trans (congrArg (fun b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) =>
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation)
        (Module.Basis.eq_of_apply_eq fun i => ?_)) (e.positive (x : M))
    exact (IsLocalFrameOn.toBasisAt_coe _ _ i).trans (IsLocalFrameOn.toBasisAt_coe _ _ i).symm

variable {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {R : Set M}

/-- A frame of the lift `L`: a unit quaternion at each point of each piece, which the changes of
frames carry into each other. -/
structure LiftFrame (L : SpinLift P R) where
  /-- The frame in the pieces. -/
  toFun : A.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]
  norm_eq_one : ∀ p ∈ L.pieces, ∀ x ∈ p.2, ‖toFun p x‖ = 1
  contDiffOn_toFun : ∀ p ∈ L.pieces, ContDiffOn ℝ ∞ (toFun p) p.2
  lift_mul : ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
    A.chart p.1 x = A.chart q.1 y → L.lift p q x y * toFun p x = toFun q y

namespace LiftFrame

variable {U : Opens M} {L : SpinLift P U} (σ : LiftFrame L)

/-- A piece of the lift over the point `u`. -/
def piece (L : SpinLift P U) (u : U) : A.Index × Set (Coord 3) :=
  (L.exists_piece u u.2).choose

/-- The point of this piece over `u`. -/
def point (L : SpinLift P U) (u : U) : Coord 3 :=
  (L.exists_piece u u.2).choose_spec.2.choose

omit [IsManifold (𝓡 3) ∞ M] in
/-- The piece and the point lie over `u`. -/
theorem piece_mem (L : SpinLift P U) (u : U) : piece L u ∈ L.pieces ∧ point L u ∈ (piece L u).2 ∧
    A.chart (piece L u).1 (point L u) = u :=
  ⟨(L.exists_piece u u.2).choose_spec.1, (L.exists_piece u u.2).choose_spec.2.choose_spec⟩

/-- The components in the chart `i` at the point `x` of the tangent vector `v` of the manifold. -/
def components (A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)) (i : A.Index) (x : Coord 3)
    (v : TangentSpace (𝓡 3) (A.chart i x)) : Coord 3 :=
  (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x).inverse v

/-- A one-form with values in the adjoint bundle, read in a frame of the lift and a frame of the
manifold. -/
def read (e : OrientedFrame o) (b : FrameOneForm A) : Form U := fun a u =>
  star (σ.toFun (piece L u) (point L u)) *
    (∑ μ, components A (piece L u).1 (point L u) (e.toFun a (A.chart (piece L u).1 (point L u))) μ •
      spinValue (b (piece L u).1 (point L u) μ)) * σ.toFun (piece L u) (point L u)

/-- A connection, read in a frame of the lift and a frame of the manifold. -/
def form (e : OrientedFrame o) (B : FrameOneForm A) : Form U := fun a u =>
  σ.read e B a u + star (σ.toFun (piece L u) (point L u)) *
    fderiv ℝ (σ.toFun (piece L u)) (point L u)
      (components A (piece L u).1 (point L u)
        (e.toFun a (A.chart (piece L u).1 (point L u))))

end LiftFrame

end FurtherProofs.InstantonKnot
