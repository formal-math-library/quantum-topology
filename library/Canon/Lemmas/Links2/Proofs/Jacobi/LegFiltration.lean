import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Legs
import Canon.Published2.JacobiDiagram.LegFiltration

/-!
# The filtration by the number of legs

The proofs use the span `Canon.FiniteType.legsBelow` of the open Jacobi diagrams with fewer than a
given number of legs. These are the submodules of the official filtration by the number of legs.

## Main statement

* `Published2.Links.Jacobi.map_legsBelow`
-/

open Jacobi Canon.FiniteType

namespace Published2.Links.Jacobi

/-- The open diagrams with fewer than `l + 1` legs span the official submodule of the diagrams with
at most `l` legs; with fewer than `0` legs there are none (`Canon.FiniteType.legsBelow_zero`). -/
theorem map_legsBelow (R : Type*) [CommRing R] (C : Type) (l : ℕ) :
    (legsBelow R C (l + 1)).map (tangleSpaceEquiv R (Skeleton.circles 0) C).toLinearMap =
      Published2.JacobiDiagram.atMostLegs R _ l := by
  have hcard : ∀ {T : TangleDiagram ((Skeleton.circles 0).Component ⊕ C)}
      {D : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) C}, Matching T D →
        Fintype.card T.L = D.numLegs := fun {T D} m => by
    have : IsEmpty (Σ x, Fin (D.numPoints x)) := ⟨fun p => p.1.elim Fin.elim0 Fin.elim0⟩
    rw [Fintype.card_congr (m.leg.trans (Equiv.emptySum _ _)), Fintype.card_fin]
  rw [legsBelow, Submodule.map_span, Published2.JacobiDiagram.atMostLegs]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨D, h, hl, rfl⟩, rfl⟩
    have m := matchingToTangle D h
    exact ⟨_, (hcard m).trans_le (Nat.le_of_lt_succ hl), tangleSpaceEquiv_mk R m h⟩
  · rintro ⟨T, hl, rfl⟩
    obtain ⟨D, ⟨m⟩⟩ := exists_matching T
    exact ⟨_, ⟨D, m.hasNoClosedComponent, Nat.lt_succ_of_le ((hcard m).symm.trans_le hl), rfl⟩,
      tangleSpaceEquiv_mk R m _⟩

end Published2.Links.Jacobi
