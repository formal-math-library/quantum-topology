import Canon.Bridge.Proofs.Diagram.Cable
import Canon.Bridge.Proofs.Diagram.Code

/-!
# Cables of the two codes of link diagrams

The codes `Canon.LinkDiagram` carry directions and build their blackboard cables along them; the
official codes `Diagram.PD` build theirs from grids of crossings on the darts.  The cable of a
planar code, with the directions forgotten, is the official cable with the same numbers of
parallels, up to the names of the crossings and slots.

## Main results

* `Published3.Links.LinkDiagram.exists_iso_ofUnoriented_cable`: the cables agree.
-/

namespace Published3.Links.LinkDiagram

open Diagram.PD

variable {D : Canon.UnorientedDiagram} {P : Diagram.PD}

/-- A code with the picture of an official code is planar. -/
theorem isPlanar_of_slotMatch (M : SlotMatch D P) : D.IsPlanar := by
  refine D.isPlanar_iff_isPlanarPairing.2 ⟨D.dartEdge_dartEdge, ?_⟩
  refine Diagram.planar_of_conj P.edge_edge D.dartEdge_dartEdge M.dart.symm M.crossingEquiv.symm
    (fun d => ?_) (fun d => ?_) (fun d => ?_)
    ((Diagram.isPlanarPairing_iff P.edge_edge).1 P.planar.out)
  · obtain ⟨x, rfl⟩ := M.dart.surjective d
    refine (congrArg Prod.fst (M.dart.symm_apply_apply x)).trans ?_
    exact (M.crossingEquiv.eq_symm_apply.2 (M.dart_fst x).symm)
  · obtain ⟨x, rfl⟩ := M.dart.surjective d
    refine (M.dart.symm_apply_eq.2 (M.dart_turn x).symm).trans ?_
    exact (congrArg D.turn (M.dart.symm_apply_apply x)).symm
  · obtain ⟨x, rfl⟩ := M.dart.surjective d
    refine (congrArg D.edge (M.dart.symm_apply_apply x)).trans ?_
    exact (M.dart.symm_apply_eq.2 (M.dart_edge x).symm).symm

/-- Codes with one picture differ by the names of the crossings and slots. -/
theorem iso_of_slotMatch (M : SlotMatch D P) (h : D.IsPlanar) : (ofUnoriented D h).Iso P := by
  have hd : ∀ (c : Fin D.numCrossings) (i : ZMod 4),
      M.dart (c, i) = (M.crossingEquiv c, i + (M.dart (c, 0)).2) := fun c i => by
    refine (M.dart_eq c i).trans (Prod.ext rfl ?_)
    exact (add_comm _ _).trans (congrArg (· + _) (ZMod.natCast_zmod_val i))
  refine ⟨M.loops_eq, M.crossingEquiv, fun c => (M.dart (c, 0)).2, fun c i => ?_, fun c i => ?_⟩
  · exact (congrArg P.edge (hd c i).symm).trans ((M.dart_edge (c, i)).symm.trans (hd _ _))
  · refine (congrArg P.isOver (hd c i).symm).trans ((M.isOver_dart (c, i)).trans ?_)
    exact (beq_true _).symm

/-- The slots of a planar code are the darts of the official code read from it. -/
def slotMatchOfUnoriented (h : D.IsPlanar) : SlotMatch D (ofUnoriented D h) where
  dart := Equiv.refl _
  dart_edge _ := rfl
  dart_turn _ := rfl
  isOver_one _ := rfl
  loops_eq := rfl

/-- The components of a planar code are those of the official code read from it: the component
through a slot is the component through the dart, and the free circles are the loops. -/
theorem exists_componentEquiv (h : D.IsPlanar) :
    ∃ κ : D.Component ≃ (ofUnoriented D h).Component,
      (∀ x, κ (D.componentOf x) = (ofUnoriented D h).componentOf x) ∧
        ∀ k, κ (Sum.inr k) = (ofUnoriented D h).loopComponent k := by
  set P := ofUnoriented D h
  let F : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → D.Component :=
    Sum.elim D.componentOf Sum.inr
  let G : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles → P.Component :=
    Sum.elim P.componentOf P.loopComponent
  have hF : F.Surjective := by
    rintro (⟨S, hS⟩ | k)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
      exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr k, rfl⟩
  have hG : G.Surjective := fun a => by
    rcases P.exists_eq_componentOf_or_loopComponent a with ⟨x, rfl⟩ | ⟨k, rfl⟩
    exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr k, rfl⟩]
  have key : ∀ u v, F u = F v ↔ G u = G v := by
    rintro (x | k) (y | l)
    · have he : Canon.generatedSetoid D.edge D.opposite = P.componentSetoid :=
        le_antisymm (Setoid.eqvGen_le fun _ _ hab => .rel _ _ (hab.imp Eq.symm Eq.symm))
          (Setoid.eqvGen_le fun _ _ hab => .rel _ _ (hab.imp Eq.symm Eq.symm))
      exact D.componentOf_eq_iff.trans
        ((iff_of_eq (congrArg (· x y) he)).trans (P.componentOf_eq_iff_rel x y).symm)
    · exact iff_of_false Sum.inl_ne_inr (P.componentOf_ne_loopComponent x l)
    · exact iff_of_false Sum.inr_ne_inl (P.componentOf_ne_loopComponent y k).symm
    · exact Sum.inr_injective.eq_iff.trans P.loopComponent_injective.eq_iff.symm
  have hs : ∀ u, G (Function.surjInv hF (F u)) = G u := fun u =>
    (key _ _).1 (Function.surjInv_eq hF (F u))
  refine ⟨Equiv.ofBijective (fun a => G (Function.surjInv hF a)) ⟨fun a b hab => ?_, fun b => ?_⟩,
    fun x => hs (Sum.inl x), fun k => hs (Sum.inr k)⟩
  · rw [← Function.surjInv_eq hF a, ← Function.surjInv_eq hF b]
    exact (key _ _).2 hab
  · obtain ⟨u, rfl⟩ := hG b
    exact ⟨F u, hs u⟩

/-- **The cables agree.** The components of a planar code correspond to those of the official code
read from it, and for all numbers of parallels of the components the cable of the code, without its
directions, is the official cable up to the names of the crossings and slots. -/
theorem exists_iso_ofUnoriented_cable {D : Canon.LinkDiagram} (h : D.IsPlanar) :
    ∃ κ : D.Component ≃ (ofUnoriented D.toUnorientedDiagram h).Component,
      (∀ x, κ (D.componentOf x) = (ofUnoriented D.toUnorientedDiagram h).componentOf x) ∧
      (∀ k, κ (Sum.inr k) = (ofUnoriented D.toUnorientedDiagram h).loopComponent k) ∧
      ∀ m : D.Component → ℕ, ∃ hm : (D.cable m).IsPlanar,
        (ofUnoriented (D.cable m).toUnorientedDiagram hm).Iso
          ((ofUnoriented D.toUnorientedDiagram h).cable (m ∘ κ.symm)) := by
  obtain ⟨κ, hκ, hκ'⟩ := exists_componentEquiv h
  refine ⟨κ, hκ, hκ', fun m => ?_⟩
  have M := (slotMatchOfUnoriented h).cable κ hκ (m ∘ κ.symm)
  have hm : (fun i => (m ∘ κ.symm) (κ i)) = m := funext fun i => congrArg m (κ.symm_apply_apply i)
  rw [hm] at M
  exact ⟨isPlanar_of_slotMatch M, iso_of_slotMatch M _⟩

end Published3.Links.LinkDiagram
