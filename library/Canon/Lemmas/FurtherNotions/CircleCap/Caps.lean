/-
Annuli that cap several circles.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Cap

/-!
# Capping several circles

## Main definitions

* `FurtherNotions.CircleCap.circles`, `FurtherNotions.CircleCap.capIntervals`: several circles and as many
  intervals with both ends on a brane.
* `FurtherNotions.CircleCap.caps`: one annulus for each circle.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization

variable {L : Type u}

variable (L) in
/-- Several circles. -/
def circles : ℕ → OpenClosedBoundary L
  | 0 => ⟨0, 0, Fin.elim0, Fin.elim0⟩
  | n + 1 => (circles n).union (circleBoundary L)

/-- Several intervals with both ends on the brane `b`. -/
def capIntervals (b : L) : ℕ → OpenClosedBoundary L
  | 0 => ⟨0, 0, Fin.elim0, Fin.elim0⟩
  | n + 1 => (capIntervals b n).union (capInterval b)

/-- One annulus for each circle. -/
def caps (K : Type w) [CommRing K] (d : ℤ) (b : L) :
    ∀ n, SurfaceChains K d (circles L n) (capIntervals b n)
  | 0 => surfaceId K d _
  | n + 1 => CellList.unionChains K d _ _ _ _ (caps K d b n) (chainClass K d (capCell b))

end FurtherNotions.CircleCap

end
