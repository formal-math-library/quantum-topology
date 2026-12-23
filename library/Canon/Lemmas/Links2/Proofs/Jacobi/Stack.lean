/-
Stacking of Jacobi diagrams on strands: the operation of the proofs and the official one.
-/
import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces
import Canon.Other.Proofs.FiniteType.Jacobi.Product

/-!
# Stacking of Jacobi diagrams on strands

Two Jacobi diagrams on the same strands, with free legs of any colours, are put on top of each
other.  The strands of the proofs point upwards, so the vertices of the lower diagram come first
along them.  The official strands point downwards, and the legs of the upper diagram come first.
Turned upside down, `Canon.FiniteType.JacobiDiagram.stack D D'` is therefore the official
`Jacobi.TangleDiagram.stack` with `D'` on top of `D`, for all numbers of strands and all colours,
and the same holds for the products of classes of diagrams.

## Main statements

* `Published2.Links.JacobiStack.nonempty_matching_stack`: stacking of diagrams.
* `Published2.Links.JacobiStack.tangleSpaceEquiv_stackProduct`: the products of classes.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram
open Published2.Links.Jacobi

namespace Published2.Links.JacobiStack

variable {m : ℕ} {C : Type} {T T' : TangleDiagram ((Skeleton.strands m).Component ⊕ C)}
  {D D' : JacobiDiagram (Skeleton.strands m) C}

/-- **Stacking of diagrams.**  If `D` and `D'` are the official diagrams `T` and `T'`, then `D`
stacked on `D'` is the official diagram in which, along the orientation of the strands, the legs of
`T'` come first and those of `T` follow. -/
theorem nonempty_matching_stack (e : Matching T D) (e' : Matching T' D') :
    Nonempty (Matching (T'.stack T) (D.stack D')) := by
  let H := halfEdgeEquiv e.vertex e.leg
  let H' := halfEdgeEquiv e'.vertex e'.leg
  let E : HalfEdge (T'.V ⊕ T.V) (T'.L ⊕ T.L) ≃ (D.stack D').Ends :=
    (Diagram.sumEquiv T'.V T.V T'.L T.L).symm.trans (((Equiv.sumComm _ _).trans
      (H.sumCongr H')).trans (Equiv.ofBijective _ (D.stackEnd_bijective D')))
  have h₁ : ∀ a, E (Diagram.sumEquiv _ _ _ _ (.inl a)) = D.stackEnd D' (.inr (H' a)) := fun a => by
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have h₂ : ∀ a, E (Diagram.sumEquiv _ _ _ _ (.inr a)) = D.stackEnd D' (.inl (H a)) := fun a => by
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine Matching.nonempty_of_equiv (T := T'.stack T) (D := D.stack D') E
    (((Equiv.sumComm _ _).trans (e.vertex.sumCongr e'.vertex)).trans finSumFinEquiv)
    (fun v i => ?_) (fun a => ?_) (fun x => ?_) fun c l hl => ?_
  · rcases v with v | v
    · exact h₁ (.inl (v, i))
    · exact h₂ (.inl (v, i))
  · obtain ⟨a | a, rfl⟩ := (Diagram.sumEquiv _ _ _ _).surjective a
    · exact (congrArg _ (h₁ a)).trans ((D.mate_stack D' _).trans ((congrArg (fun a =>
        D.stackEnd D' (.inr a)) (e'.mate_apply a)).trans ((h₁ _).symm.trans
          (congrArg E (Diagram.sum_pair_inl _ _ _).symm))))
    · exact (congrArg _ (h₂ a)).trans ((D.mate_stack D' _).trans ((congrArg (fun a =>
        D.stackEnd D' (.inl a)) (e.mate_apply a)).trans ((h₂ _).symm.trans
          (congrArg E (Diagram.sum_pair_inr _ _ _).symm))))
  · have k₁ := congrArg (List.map fun a => D.stackEnd D' (.inr a)) (e'.map_inr_leg x)
    have k₂ := congrArg (List.map fun a => D.stackEnd D' (.inl a)) (e.map_inr_leg x)
    rw [List.map_map, List.map_ofFn] at k₁ k₂
    refine (List.map_append ..).trans (Eq.trans (congrArg₂ (· ++ ·)
      ((List.map_map (f := Sum.inl) (g := fun l => E (.inr l))).trans
        ((List.map_congr_left fun l _ => h₁ (.inr l)).trans k₁))
      ((List.map_map (f := Sum.inr) (g := fun l => E (.inr l))).trans
        ((List.map_congr_left fun l _ => h₂ (.inr l)).trans k₂))) ?_)
    exact (List.ofFn_add (f := fun p : Fin (D'.numPoints x + D.numPoints x) =>
      (pointEnd x p : (D.stack D').Ends))).symm
  · rcases List.mem_append.1 hl with h | h <;> obtain ⟨l, h', rfl⟩ := List.mem_map.1 h
    · obtain ⟨j, hj, rfl⟩ := e'.exists_leg_eq_inr h'
      exact ⟨j.natAdd _, (h₁ (.inr l)).trans
        (congrArg (fun a => D.stackEnd D' (.inr (.inr a))) hj), Fin.append_right _ _ j⟩
    · obtain ⟨j, hj, rfl⟩ := e.exists_leg_eq_inr h'
      exact ⟨j.castAdd _, (h₂ (.inr l)).trans
        (congrArg (fun a => D.stackEnd D' (.inl (.inr a))) hj), Fin.append_left _ _ j⟩

variable (R : Type*) [CommRing R]

/-- On strands the sites are intervals and free colours. -/
theorem kinds_strands (s : (Skeleton.strands m).Component ⊕ C) :
    BasedSpace.basedKinds Sum.isLeft C s = .interval ∨
      BasedSpace.basedKinds Sum.isLeft C s = .asterisk := by
  rcases s with (x | x) | c
  exacts [x.elim0, .inl rfl, .inr rfl]

/-- **The product of the classes of diagrams on strands** is the official one with the factors
exchanged. -/
theorem tangleSpaceEquiv_stackProduct (a b : StarredSpace R (Skeleton.strands m) C) :
    tangleSpaceEquiv R _ C (JacobiSpace.stackProduct a b) =
      TangleSpace.stack R _ kinds_strands (tangleSpaceEquiv R _ C b)
        (tangleSpaceEquiv R _ C a) := by
  let t := (tangleSpaceEquiv R (Skeleton.strands m) C).toLinearMap
  suffices h : JacobiSpace.stackProduct.compr₂ t =
      ((TangleSpace.stack R _ kinds_strands).compl₁₂ t t).flip from
    LinearMap.congr_fun (LinearMap.congr_fun h a) b
  refine JacobiModule.linearMap_ext fun D hD => JacobiModule.linearMap_ext fun D' hD' => ?_
  obtain ⟨e⟩ := nonempty_matching_stack (matchingToTangle D hD) (matchingToTangle D' hD')
  refine (congrArg t (JacobiSpace.stackProduct_mk hD hD')).trans ?_
  refine (tangleSpaceEquiv_mk R e _).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun a b => TangleSpace.stack R _ kinds_strands a b)
    (tangleSpaceEquiv_mk R (matchingToTangle D' hD') hD').symm
    (tangleSpaceEquiv_mk R (matchingToTangle D hD) hD).symm)
  exact (TangleSpace.stack_of_of ..).symm

end Published2.Links.JacobiStack
