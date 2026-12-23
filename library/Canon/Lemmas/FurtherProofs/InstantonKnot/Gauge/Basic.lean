/-
Riemannian manifolds and vector bundles with metric connections, in frames that need not be
continuous.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Canon.Manifold.FrameCalculus

/-!
# Sections as functions

On an oriented Riemannian manifold `M` choose an orthonormal frame at every point, without asking
for continuity, and in the same way an orthonormal frame of each fibre of a vector bundle with a
metric connection.  Then sections of the bundle are functions on `M` with values in one space `V`,
and everything that happens at one point is the same as for a trivial bundle over a parallelisable
manifold.  Smoothness and derivatives are read in gauges: frames which are smooth on open sets and
differ from the chosen ones by rotations.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame I M n`: the frames of the manifold.
* `FurtherProofs.InstantonKnot.MetricBundle T V`: a vector bundle with a metric connection.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth`: the smooth sections.
* `FurtherProofs.InstantonKnot.MetricBundle.deriv`: the covariant derivative along the frame.
* `FurtherProofs.InstantonKnot.QuaternionBundle T`: a bundle of quaternion algebras.  Its
  imaginary part is any bundle with structure group `SO(3)`, and its sections of norm one are the
  gauge transformations of determinant one.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- An oriented Riemannian manifold of dimension `n`, given by an orthonormal frame at each point,
which need not be continuous, and by gauges: frames which are smooth on open sets and turned
against it. -/
structure MetricFrame (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (n : ℕ) where
  /-- The frame. -/
  frame : Fin n → (x : M) → TangentSpace I x
  /-- The index set of the gauges. -/
  Index : Type
  countable_index : Countable Index
  /-- The open set on which a gauge is smooth. -/
  source : Index → Set M
  isOpen_source (k : Index) : IsOpen (source k)
  exists_mem_source (x : M) : ∃ k, x ∈ source k
  /-- The rotation from the frame to the gauge. -/
  turn : Index → M → Matrix (Fin n) (Fin n) ℝ
  turn_mem (k : Index) (x : M) : turn k x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ
  measurable_turn (k : Index) (i j : Fin n) : Measurable[borel M] fun x => turn k x i j
  isLocalFrameOn (k : Index) :
    IsLocalFrameOn I E ∞ (fun i x => ∑ j, turn k x i j • frame j x) (source k)

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace MetricFrame

variable (T : MetricFrame I M n)

/-- A gauge around each point. -/
def index (x : M) : T.Index := (T.exists_mem_source x).choose

theorem mem_source_index (x : M) : x ∈ T.source (T.index x) := (T.exists_mem_source x).choose_spec

end MetricFrame

/-- A vector bundle with a metric connection over a Riemannian manifold.  Its fibres are identified
with `V`, without continuity.  The bundle has the same gauges as the manifold: `turn k` is the
rotation from the identification of a fibre to that of the gauge `k`, and `form k i` is the
potential of the connection in this gauge along the `i`-th vector of the frame. -/
structure MetricBundle (T : MetricFrame I M n) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  /-- The rotation from the identification of the fibre to the gauge. -/
  turn : T.Index → M → V ≃ₗᵢ[ℝ] V
  measurable_turn (k : T.Index) (p : V) : @Measurable M V (borel M) (borel V) fun x => turn k x p
  contMDiffOn_turn (k l : T.Index) (p : V) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => turn k x ((turn l x).symm p)) (T.source k ∩ T.source l)
  /-- The potential of the connection in the gauge. -/
  form : T.Index → Fin n → M → V →ₗ[ℝ] V
  contMDiffOn_form (k : T.Index) (i : Fin n) (p : V) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => ∑ j, T.turn k x i j • form k j x p) (T.source k)
  inner_form (k : T.Index) (i : Fin n) (x : M) (p q : V) :
    ⟪form k i x p, q⟫ + ⟪p, form k i x q⟫ = 0
  /-- The law of the change of gauge. -/
  turn_form (k l : T.Index) (i : Fin n) (x : M) (p : V) : x ∈ T.source k → x ∈ T.source l →
    turn k x ((turn l x).symm (form l i x p)) =
      frameDeriv T.frame i (fun y => turn k y ((turn l y).symm p)) x +
        form k i x (turn k x ((turn l x).symm p))

namespace MetricBundle

variable {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (F : MetricBundle T V)

/-- A section in a gauge. -/
def read (k : T.Index) (f : M → V) (x : M) : V := F.turn k x (f x)

/-- The function `f` is a smooth section. -/
def IsSmooth (f : M → V) : Prop :=
  ∀ k, ContMDiffOn I 𝓘(ℝ, V) ∞ (F.read k f) (T.source k)

/-- The covariant derivative of a section along the `i`-th vector of the frame. -/
def deriv (i : Fin n) (f : M → V) (x : M) : V :=
  (F.turn (T.index x) x).symm (frameDeriv T.frame i (F.read (T.index x) f) x +
    F.form (T.index x) i x (F.read (T.index x) f x))

end MetricBundle

/-- A bundle of quaternion algebras with a connection. -/
structure QuaternionBundle (T : MetricFrame I M n) extends MetricBundle T ℍ[ℝ] where
  turn_mul (k : T.Index) (x : M) (p q : ℍ[ℝ]) : turn k x (p * q) = turn k x p * turn k x q
  form_mul (k : T.Index) (i : Fin n) (x : M) (p q : ℍ[ℝ]) :
    form k i x (p * q) = form k i x p * q + p * form k i x q

end FurtherProofs.InstantonKnot
