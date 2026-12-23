/-
A knot of the space as a link with one circle and no arc.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Links2.Proofs.Clasper.ProperLink
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.VassilievSpace
import Canon.Published2.ProperLink

/-!
# Knots as links with one circle

The proofs regard a knot `L` of `ℝ³`, run once in the time one, as the link `L.toProperLink` with
one circle and no arc.  It is the official `Published2.ProperLink.ofLink K` of the official knot `K`
with the same points, run once in the time `2π`.

## Main results

* `Published2.Links.ProperLink.isSame_ofLink_iff`: the two links agree exactly when the knots do.
* `Published2.Links.ProperLink.exists_isSame_ofLink`: every knot of the proofs is an official knot.
-/

open Published2.ProperLink
open scoped Manifold

namespace Published2.Links.ProperLink

/-- **A knot as a link with one circle.**  The link `L.toProperLink` of a knot `L` of the proofs is
the official link `ofLink K` of an official knot `K` exactly when `L` and `K` run through the same
points, the first in the time one and the second in the time `2π`. -/
theorem isSame_ofLink_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {L : Canon.Knot}
    {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    (hK : ∀ j s, K j s ∈ (𝓡 3).interior (EuclideanSpace ℝ (Fin 3))) :
    IsSame (ofLink (P := P) K hK) L.toProperLink ↔ ∀ t, L.curve t = K 0 (2 * Real.pi * t) :=
  ⟨fun h => h.circle 0, fun h => ⟨fun j t => Subsingleton.elim 0 j ▸ h t, fun i => i.elim0⟩⟩

/-- Every knot of the proofs is an official knot, and the two are the same link with one circle. -/
theorem exists_isSame_ofLink (L : Canon.Knot) (P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (hK : ∀ j s, K j s ∈ (𝓡 3).interior (EuclideanSpace ℝ (Fin 3))),
      IsSame (ofLink (P := P) K hK) L.toProperLink :=
  ⟨.ofPeriodOne L.1 (finCongr L.2.symm), fun _ _ => BoundarylessManifold.isInteriorPoint,
    (isSame_ofLink_iff _).2 fun t => by
      rw [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ (by positivity), Canon.Knot.curve_apply]⟩

end Published2.Links.ProperLink
