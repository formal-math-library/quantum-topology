/-
Sections on the manifold over an orbifold which an involution keeps up to a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push

/-!
# Twisted sections

Let `m` be an involution of the manifold over an orbifold and `u` a gauge transformation of a bundle
on it.  A twisted section is kept by `m`, followed by the product with `u`.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsMoving`: a move acts non-trivially on the fibres.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTwisted`: twisted sections.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} (F : QuaternionBundle T) (m : Move I X)

/-- At each point some section is not kept by the move `m`. -/
def IsMoving : Prop := ∀ y, ∃ c, F.onCover.IsSmooth c ∧ F.along m c y ≠ c y

/-- Over `U` the function `G` is a section of the bundle on the manifold, and the involution `m`,
followed by the product with `u`, keeps it. -/
structure IsTwisted (u : Cover I X → ℍ[ℝ]) (U : Set X) (G : Cover I X → ℍ[ℝ]) : Prop where
  isSmoothAt {y : Cover I X} : proj y ∈ U → F.onCover.IsSmoothAt G y
  eq_mul {y : Cover I X} : proj y ∈ U → y ∈ regular → G y = u y * G (move m y)

end FurtherProofs.Orbifold.QuaternionBundle
