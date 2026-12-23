/-
Some of the banded points of a surface, with other colours.
-/
import Canon.WRT.BandedPoints

/-!
# Some of the banded points of a surface

* `FurtherTheorems.GraphLikeBasis.subPoints`: some of the banded points of a surface, with any colours.
-/

open BordismB WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The banded points `j i` of `P`, with the colours `colour i`. -/
def subPoints {S : ExtendedSurface} (P : BandedPoints S) {n : ℕ} (j : Fin n ↪ Fin P.count)
    (colour : Fin n → ℕ) : BandedPoints S where
  count := n
  interval i := P.interval (j i)
  colour := colour
  contMDiffOn_interval i := P.contMDiffOn_interval (j i)
  mfderivWithin_interval_ne_zero i := P.mfderivWithin_interval_ne_zero (j i)
  interval_injective i i' t ht s hs h :=
    (P.interval_injective (j i) (j i') t ht s hs h).imp_left fun h => j.injective h

end FurtherTheorems.GraphLikeBasis
