/-
Linking numbers of a link with the components of another one in the proofs.
-/
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Knot.GaussFormula
import Canon.Other.Proofs.Manifold.Surgery.Charge
import Canon.Published2.FramedLinkWrithe.Basic

/-!
# Linking numbers of a link with a component

For two disjoint links `L` and `C` of `ℝ³` the proofs use the sum of the linking numbers of the
components of `C` with the `i`-th component of `L`, `Canon.Link.locusCharge`.  It is the official
linking number of the link `C` with that component.

## Main statement

* `Published2.Links.LocusCharge.locusCharge_eq`
-/

open scoped Manifold

namespace Published2.Links.LocusCharge

/-- For disjoint links `L` and `C` of `ℝ³`, with their components numbered by `e` and `e'`, the
number of the proofs for the `i`-th component of `L` is the official linking number of `C` with this
component. -/
theorem locusCharge_eq {m n : ℕ} {L C : Canon.Link}
    (h : ∀ i j, Canon.AreDisjointLoops (C.curve j) (L.curve i)) (e : Fin n ≃ Fin L.numComponents)
    (e' : Fin m ≃ Fin C.numComponents) (i : Fin n) :
    L.locusCharge C h (e i) = FramedLinkWrithe.linkingNumber (Knot.Link.ofPeriodOne C e')
      ((Knot.Link.ofPeriodOne L e).component i) := by
  rw [Canon.Link.locusCharge, FramedLinkWrithe.linkingNumber, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_one, Knot.linkingNumber_eq_curveLinkingNumber, Knot.lk,
    Knot.integral_det_eq_linkingIntegral]
  rfl

end Published2.Links.LocusCharge
