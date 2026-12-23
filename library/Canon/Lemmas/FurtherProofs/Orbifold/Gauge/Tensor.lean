/-
Tensor products of a metric bundle over an orbifold with a bundle given by matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Tensor
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# Tensor products over orbifolds

A vector bundle with a metric connection can be given by orthogonal matrices and antisymmetric
matrices.  Its tensor product with any metric bundle is a metric bundle whose fibre is a power of
the given fibre.

## Main definitions

* `FurtherProofs.Orbifold.MatrixBundle T m`: a vector bundle given by matrices.
* `FurtherProofs.Orbifold.MetricBundle.tensor`: the tensor product.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n m : ℕ}

/-- A vector bundle with a metric connection over a Riemannian orbifold, given by orthogonal
matrices and the antisymmetric matrices of the connection in the gauges. -/
structure MatrixBundle (T : MetricFrame I X n) (m : ℕ) where
  /-- The bundle over the manifold. -/
  cover : InstantonKnot.MatrixBundle T.cover m
  turn_carry {a : Move I X} {k : T.cover.Index} {y : Cover I X} : IsMatched a y →
    y ∈ T.cover.source k → cover.turn (T.carry a k) (move a y) = cover.turn k y
  form_carry {a : Move I X} {k : T.cover.Index} {y : Cover I X} (i : Fin n) : IsMatched a y →
    y ∈ T.cover.source k → cover.form (T.carry a k) i (move a y) = cover.form k i y

/-- **The tensor product** with a bundle given by matrices. -/
def MetricBundle.tensor {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (Q : MatrixBundle T m) :
    MetricBundle T (PiLp 2 fun _ : Fin m => V) where
  cover := F.cover.tensor Q.cover
  turn_carry h hk := by
    ext a i
    rw [F.cover.tensor_turn_apply, F.cover.tensor_turn_apply, F.turn_carry h hk, Q.turn_carry h hk]
  form_carry i h hk := by
    ext a j
    rw [F.cover.tensor_form_apply, F.cover.tensor_form_apply, F.form_carry i h hk,
      Q.form_carry i h hk]

end FurtherProofs.Orbifold
