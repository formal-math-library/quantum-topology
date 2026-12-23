import Canon.Lemmas.Links3.Proofs.Diagram.MultiplePoints
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatView

/-!
# Points over the crossings of a knot in bridge position

The proofs about two-bridge knots take the points of space over or under which another point of a
given set lies. Within the set these are its points over the official crossing points of the
vertical projection; outside they are all points over or under the set.

## Main results

* `Published3.Links.inter_doubledSet`: the points of the set.
* `Published3.Links.doubledSet_diff`: the other points.
-/

namespace Published3.Links

open Published2.LinkProjection

variable (K : Set (EuclideanSpace ℝ (Fin 3)))

/-- **The points of a set over the crossing points of its projection** are those over or under which
there is another point of the set. -/
theorem inter_doubledSet :
    K ∩ Canon.PlatModel.doubledSet K =
      K ∩ (fun p => (p 0, p 1)) ⁻¹' crossings (fun p => (p 0, p 1)) K := by
  rw [← branchPoints_eq]
  rfl

/-- Outside the set these are all points over or under it. -/
theorem doubledSet_diff : Canon.PlatModel.doubledSet K \ K =
    (fun p => (p 0, p 1)) ⁻¹' ((fun p => (p 0, p 1)) '' K) \ K := by
  ext p
  refine and_congr_left fun hp => ⟨?_, ?_⟩
  · rintro ⟨q, hq, -, h0, h1⟩
    exact ⟨q, hq, Prod.ext h0 h1⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, fun h => hp (h ▸ hq), congrArg Prod.fst h, congrArg Prod.snd h⟩

end Published3.Links
