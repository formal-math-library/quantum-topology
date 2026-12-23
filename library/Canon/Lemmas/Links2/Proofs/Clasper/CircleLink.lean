/-
Knots of the space as links without arcs: the version of the closures of pure braids.
-/
import Canon.Lemmas.Links2.Proofs.Clasper.KnotAsLink
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Closure

/-!
# Knots as links without arcs

The proofs on closures of pure braids regard a knot `L` of `ℝ³`, run once in the time one, as the
link `Canon.PureBraidClosure.ofKnot L` with one circle. It is the official link without arcs
`Published2.ProperLink.ofLink K` of the official knot `K` with the same points.

## Main results

* `Published2.Links.CircleLink.isSame_ofLink_iff`: the two links agree exactly when the knots do.
* `Published2.Links.CircleLink.exists_isSame_ofLink`: every knot of the proofs is an official knot.
-/

open Published2.ProperLink Published2.Links.ProperLink
open scoped Manifold

namespace Published2.Links.CircleLink

variable {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- **A knot as a link without arcs.**  The link `ofKnot L` of a knot `L` of the proofs is the
official link `ofLink K` of an official knot `K` exactly when `L` and `K` run through the same
points, the first in the time one and the second in the time `2π`. -/
theorem isSame_ofLink_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {L : Canon.Knot}
    (hK : ∀ j s, K j s ∈ (𝓡 3).interior (EuclideanSpace ℝ (Fin 3))) :
    IsSame (ofLink (P := P) K hK) (Canon.PureBraidClosure.ofKnot L) ↔
      ∀ t, L.curve t = K 0 (2 * Real.pi * t) :=
  ProperLink.isSame_ofLink_iff (L := L) hK

/-- Every knot of the proofs is an official knot, and the two are the same link without arcs. -/
theorem exists_isSame_ofLink (L : Canon.Knot) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (hK : ∀ j s, K j s ∈ (𝓡 3).interior (EuclideanSpace ℝ (Fin 3))),
      IsSame (ofLink (P := P) K hK) (Canon.PureBraidClosure.ofKnot L) := by
  obtain ⟨K, hK, h⟩ := ProperLink.exists_isSame_ofLink L P
  exact ⟨K, hK, (isSame_ofLink_iff hK).2 ((ProperLink.isSame_ofLink_iff hK).1 h)⟩

end Published2.Links.CircleLink
