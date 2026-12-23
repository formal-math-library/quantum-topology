import Canon.Lemmas.Links3.Proofs.Crystal.Basic
import Canon.Published3.Crystal.Connected

/-!
# Two definitions of connected crystals

`Canon.Crystal.IsConnected` asks for an element of the crystal and for a path of arrows, each of
them followed in either direction, between any two elements; the official
`Published3.IsConnectedCrystal` asks that the crystal graph without the directions of its arrows be
a connected graph.  The two agree under `Published3.Links.Crystal.equivAbstract`, which identifies
the two kinds of crystals.
-/

namespace Published3.Links.Crystal

variable {I : Type*} {D : Canon.CartanDatum I} {X : Type*} [AddCommGroup X]
  {R : Canon.RootDatum D X} {B : Type*}

/-- Two elements are joined in the graph of a relation, without its directions, exactly when they
are equivalent under the equivalence relation that it generates. -/
theorem reachable_fromRel_iff (r : B → B → Prop) (b b' : B) :
    (SimpleGraph.fromRel r).Reachable b b' ↔ Relation.EqvGen r b b' := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans _ _ _ (h.2.elim (.rel _ _) fun h => .symm _ _ (.rel _ _ h))
  · intro h
    rw [← SimpleGraph.reachable_iff_reflTransGen]
    induction h with
    | rel x y h =>
      by_cases hxy : x = y
      · rw [hxy]
      · exact SimpleGraph.Adj.reachable ⟨hxy, .inl h⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Connected crystals agree**: a crystal over a root datum is connected in the sense of
`Canon.Crystal.IsConnected` exactly when the same crystal, for the simple roots and simple coroots
of the root datum, is connected in the official sense. -/
theorem isConnected_iff (C : Canon.Crystal R B) :
    C.IsConnected ↔ IsConnectedCrystal (equivAbstract C) := by
  have h (b b' : B) : Nonempty (@Quiver.Hom B (equivAbstract C).crystalGraph b b') ↔
      ∃ i, C.f i b = some b' :=
    ⟨fun ⟨i, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨⟨i, hi⟩⟩⟩
  rw [IsConnectedCrystal, SimpleGraph.connected_iff, Canon.Crystal.IsConnected, and_comm]
  simp only [SimpleGraph.Preconnected, reachable_fromRel_iff, h]

end Published3.Links.Crystal
