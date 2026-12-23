/-
Isomorphisms over a cobordism which do not depend on the time on its ends.
-/
import Canon.TopologicalTheories.Excision.Cobordism

/-!
# Static isomorphisms

An isomorphism of bundles over a cobordism may be the same at all times of the two ends.  Such
isomorphisms commute with the translations of the ends, so that they carry the framings of the
critical points which are placed there.

## Main definition

* `FarTopology.Excision.CobordismData.IsStatic`
-/

open scoped Manifold ContDiff
open InstantonWeb

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}

/-- The rotations `τ` do not depend on the time on the whole ends, where they are `σ` and `ρ`. -/
def IsStatic (E : CobordismData a b left right S₄ w₄ φ₄) (τ : FrameZeroForm E.atlas)
    (σ : FrameZeroForm a.atlas) (ρ : FrameZeroForm b.atlas) : Prop :=
  (∀ i, ∀ t < -1, ∀ x ∈ a.atlas.domain i, τ (E.leftEnd.index i) (timeCons t x) = σ i x) ∧
    ∀ i, ∀ t > 1, ∀ x ∈ b.atlas.domain i, τ (E.rightEnd.index i) (timeCons t x) = ρ i x

end FarTopology.Excision.CobordismData
