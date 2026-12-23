/-
Collars of boundary circles of a capped surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Basic

/-!
# Collars about half discs

Some half discs of a capped surface are alone on their boundary circles. Such a half disc lies in a
collar of its circle, and the collars of several of them can be chosen disjoint from each other and
from the other half discs.

## Main definitions

* `FurtherNotions.CircleCapping.IsCollars`: such a system of collars.
* `FurtherNotions.CircleCapping.discs`, `FurtherNotions.CircleCapping.low`: the half discs, and the parts of
  the collars below a height.
-/

open Set Function Topology Manifold StatementNotions.OpenModuli BordismB OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

/-- The half-open cylinder, the model of a collar of a boundary circle. -/
abbrev Cylinder : Type := EuclideanHalfSpace 1 × Circle

variable {ι κ : Type} (M : CappedSurface ι)

/-- Disjoint collars of boundary circles, one about each of the half discs `s k`, that do not meet
the others. -/
structure IsCollars (s : κ → ι) (r R : ℝ) (c : κ → Cylinder → M.carrier) : Prop where
  isLocalDiffeomorph : ∀ k, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c k)
  injective : ∀ k, Injective (c k)
  preserves : ∀ k, (halfLine.prod circle.orientation).Preserves M.orientation (c k)
  disjoint : Pairwise fun k k' => Disjoint (range (c k)) (range (c k'))
  /-- The half discs `s k` lie in the collars, below height `1`. -/
  subset : ∀ k, M.cap (s k) '' {y | ‖y.1‖ ≤ r} ⊆ c k '' {z | halfLineCoord z.1 < 1}
  /-- The other half discs do not meet the collars. -/
  notMem : ∀ k, ∀ i ∉ range s, ∀ y, ‖y.1‖ ≤ R → M.cap i y ∉ range (c k)

/-- The union of the half discs. -/
def discs (r : ℝ) : Set M.carrier := ⋃ i, M.cap i '' {y | ‖y.1‖ < r}

variable {M} in
/-- The parts of the collars below a height. -/
def low (c : κ → Cylinder → M.carrier) (τ : ℝ) : Set M.carrier :=
  ⋃ k, c k '' {z | halfLineCoord z.1 < τ}

end FurtherNotions.CircleCapping
