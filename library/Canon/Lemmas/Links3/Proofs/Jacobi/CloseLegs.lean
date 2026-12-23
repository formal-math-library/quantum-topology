import Canon.Lemmas.Jacobi.CloseLegs
import Canon.Published2.NegativeIntegral

/-!
# Pairing up the legs of Jacobi diagrams

`Jacobi.Space.closeLegs` and `Jacobi.OpenSpace.closeLegs` glue the legs of a graph in pairs, in all
ways, and drop the circles without vertices that arise. The official sum over the pairings of the
legs, `Published2.NegativeIntegral.gluePairs`, counts such a circle as a factor `δ`, and pairs only
legs of one colour: the first two are the case of a single colour and `δ = 1`.

## Main results

* `Published3.Links.gluePairs_one`
* `Published3.Links.openSpace_closeLegs_of`
-/

open Published2.NegativeIntegral (LegPairing gluePairs)

namespace Published3.Links

/-- **Pairing up legs.** For legs of one colour, and with the value one for a circle without
vertices, the official sum over the pairings of the legs is `Jacobi.Space.closeLegs`. -/
theorem gluePairs_one (R : Type*) [CommRing R] (L : Type) [Fintype L] [DecidableEq L] :
    gluePairs (1 : R) (fun _ : L => ()) = _root_.Jacobi.Space.closeLegs R L := by
  have h0 : ∀ m : Equiv.Perm L, _root_.Jacobi.Space.closeAlong R m ≠ 0 →
      ∀ l, m (m l) = l ∧ m l ≠ l ∧ () = () := fun m hm l => by
    by_contra h
    exact hm (dif_neg fun h' => h ⟨h'.1 l, h'.2 l, rfl⟩)
  classical
  rw [_root_.Jacobi.Space.closeLegs, ← Finset.sum_filter_of_ne fun m _ => h0 m,
    Finset.sum_subtype _ (fun m => by rw [Finset.mem_filter_univ]) _, gluePairs]
  refine Finset.sum_congr (by congr!) fun m _ => ?_
  rw [_root_.Jacobi.Space.closeAlong, dif_pos ⟨fun l => (m.2 l).1, fun l => (m.2 l).2.1⟩]
  rfl

/-- **Pairing up the legs of open diagrams.** `Jacobi.OpenSpace.closeLegs` sends the class of an
open diagram to the official sum over the pairings of its legs. -/
theorem openSpace_closeLegs_of (k : Type*) [CommRing k] (D : _root_.Jacobi.TangleDiagram Unit) :
    _root_.Jacobi.OpenSpace.closeLegs k (_root_.Jacobi.TangleSpace.of k _ D) =
      gluePairs 1 (fun _ : D.L => ()) (D.graph.cls k) := by
  rw [gluePairs_one, _root_.Jacobi.OpenSpace.closeLegs_of]

end Published3.Links
