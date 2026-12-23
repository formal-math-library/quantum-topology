import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.Tangle.LinkCode
import Canon.Lemmas.Tangle.Pieces

/-!
# Connected tangle diagrams without end points

The connected pieces of a tangle diagram without end points are those of the link diagram.

## Main results

* `Published2.SymmetricQuandle.numOrbits_image`: a bijection preserves the number of orbits.
* `Published2.SymmetricQuandle.numPieces_ofLinkCode_iff`: a tangle diagram without end points is
  connected exactly when the link diagram is.
-/

namespace Published2.SymmetricQuandle

open TangleB TangleB.PD CombinatorialMapB

/-- The number of orbits does not change when the permutations are carried over by a bijection. -/
theorem numOrbits_image {α β : Type*} (e : α ≃ β) (S : Set (Equiv.Perm α)) :
    numOrbits (e.permCongrHom '' S) = numOrbits S := by
  unfold numOrbits
  have h : Subgroup.closure (e.permCongrHom '' S) =
      (Subgroup.closure S).map e.permCongrHom.toMonoidHom :=
    (MonoidHom.map_closure e.permCongrHom.toMonoidHom S).symm
  refine (Nat.card_congr (Quotient.congr e fun a b => ?_)).symm
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, h]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨e.permCongrHom g.1, Subgroup.mem_map_of_mem _ g.2⟩, ?_⟩
    exact congrArg (fun x => e (g.1 x)) (e.symm_apply_apply b)
  · rintro ⟨⟨_, g, hg, rfl⟩, hx⟩
    refine ⟨⟨g, hg⟩, e.injective ?_⟩
    exact (congrArg (fun x => e (g x)) (e.symm_apply_apply b)).symm.trans hx

/-- A tangle diagram without end points is in one piece exactly when the link diagram is
connected. -/
theorem numPieces_ofLinkCode_iff (D : Diagram.PD) :
    numPieces (ofLinkCode D).edge + (ofLinkCode D).loops = 1 ↔ D.IsConnected := by
  have h : numPieces (ofLinkCode D).edge = (RawPD.ofLinkCode D).numPieces := rfl
  let e : D.Dart ≃ (RawPD.ofLinkCode D).Dart := (Equiv.sumEmpty _ _).symm
  have he : e.permCongrHom '' ({D.rotPerm, D.edgePerm} : Set (Equiv.Perm D.Dart)) =
      {(RawPD.ofLinkCode D).rotPerm, (RawPD.ofLinkCode D).edgePerm} := by
    rw [Set.image_pair]
    congr 1
    · refine Equiv.ext fun x => ?_
      rcases x with x | x
      · exact ((RawPD.ofLinkCode D).rotPerm_apply_inl x).symm
      · exact isEmptyElim x
    · refine congrArg _ (Equiv.ext fun x => ?_)
      rcases x with x | x
      · rfl
      · exact isEmptyElim x
  rw [D.isConnected_iff_numPieces_add_loops, h, RawPD.numPieces_eq_numOrbits, ← he,
    numOrbits_image, D.numOrbits_rotPerm_edgePerm]

end Published2.SymmetricQuandle
