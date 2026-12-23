import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Links3.Proofs.Jacobi.TangleSpace
import Canon.Other.Proofs.FiniteType.Jacobi.Product

/-!
# Stacking of Jacobi diagrams on strands

The proofs about finite type invariants stack two Jacobi diagrams on strands that run upwards, with
the first diagram on top, so that the points of the second come first along each strand. The strands
of the official product `Jacobi.TangleSpace.stack` run downwards, so that the points of the first
diagram come first. With the same orientation of the strands, the first product is therefore the
second one with the factors exchanged.

## Main results

* `Published3.Links.Jacobi.tangleEquiv_stackProduct`: the two products.
-/

noncomputable section

open Canon.FiniteType (Skeleton JacobiModule StarredSpace)
open Jacobi (TangleDiagram TangleSpace SiteKind)

namespace Published3.Links.Jacobi

variable {m : ℕ} {C : Type} (D D' : Canon.FiniteType.JacobiDiagram (Skeleton.strands m) C)

/-- The univalent vertices of two diagrams as univalent vertices of the second on top of the
first. -/
def stackUnivalent : Univalent D ⊕ Univalent D' → Univalent (D'.stack D)
  | .inl (.inl ⟨c, p⟩) => .inl ⟨c, p.castAdd _⟩
  | .inl (.inr j) => .inr (j.natAdd _)
  | .inr (.inl ⟨c, p⟩) => .inl ⟨c, p.natAdd _⟩
  | .inr (.inr j) => .inr (j.castAdd _)

/-- The univalent vertices of the lower diagram. -/
theorem stackEnd_inr_inr (a : Univalent D) :
    D'.stackEnd D (.inr (.inr a)) = .inr (stackUnivalent D D' (.inl a)) := by
  rcases a with ⟨c, p⟩ | j <;> rfl

/-- The univalent vertices of the upper diagram. -/
theorem stackEnd_inl_inr (a : Univalent D') :
    D'.stackEnd D (.inl (.inr a)) = .inr (stackUnivalent D D' (.inr a)) := by
  rcases a with ⟨c, p⟩ | j <;> rfl

/-- The univalent vertices of the stacked diagram are those of the two diagrams. -/
theorem bijective_stackUnivalent : Function.Bijective (stackUnivalent D D') := by
  have h := D'.stackEnd_bijective D
  have h₁ (a) : ∃ e, D'.stackEnd D e = .inr (stackUnivalent D D' a) ∧
      e.swap = a.map .inr .inr := by
    rcases a with a | a
    exacts [⟨_, stackEnd_inr_inr D D' a, rfl⟩, ⟨_, stackEnd_inl_inr D D' a, rfl⟩]
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · obtain ⟨e, he, he'⟩ := h₁ a
    obtain ⟨f, hf, hf'⟩ := h₁ b
    obtain rfl := h.1 (he.trans ((congrArg Sum.inr hab).trans hf.symm))
    exact Function.Injective.sumMap Sum.inr_injective Sum.inr_injective (he'.symm.trans hf')
  · obtain ⟨(⟨w, i⟩ | b) | ⟨w, i⟩ | b, hb⟩ := h.2 (.inr a)
    · cases hb
    · exact ⟨.inr b, Sum.inr_injective ((stackEnd_inl_inr D D' b).symm.trans hb)⟩
    · cases hb
    · exact ⟨.inl b, Sum.inr_injective ((stackEnd_inr_inr D D' b).symm.trans hb)⟩

/-- The univalent vertices of two diagrams keep their places. -/
theorem place_stackUnivalent (a : Univalent D ⊕ Univalent D') :
    place (D'.stack D) (stackUnivalent D D' a) = Sum.elim (place D) (place D') a := by
  rcases a with (⟨c, p⟩ | j) | ⟨c, p⟩ | j
  · rfl
  · exact congrArg Sum.inr (Fin.append_right D'.colour D.colour j)
  · rfl
  · exact congrArg Sum.inr (Fin.append_left D'.colour D.colour j)

/-- The trivalent vertices of two diagrams as those of the second on top of the first. -/
def stackVertex : Fin D.numVertices ⊕ Fin D'.numVertices ≃ Fin (D'.stack D).numVertices :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

/-- The kinds of the strands and of the colours. -/
theorem starredKinds_strands (s : Place (Skeleton.strands m) C) :
    starredKinds (Skeleton.strands m) C s = SiteKind.interval ∨
      starredKinds (Skeleton.strands m) C s = SiteKind.asterisk := by
  rcases s with (c | c) | y
  exacts [c.elim0, .inl rfl, .inr rfl]

/-- The first `k + l` numbers are the first `k` and the `l` next ones. -/
theorem finRange_add (k l : ℕ) : List.finRange (k + l) =
    (List.finRange k).map (Fin.castAdd l) ++ (List.finRange l).map (Fin.natAdd k) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => Fin.ext ?_
  rw [List.getElem_append]
  split_ifs with h
  · simp
  · simp only [List.length_map, List.length_finRange, not_lt] at h
    simp [h]

/-- Two diagrams, the first below the second on upward strands, are the official product of the two
diagrams. -/
theorem iso_stack (h : D.HasNoClosedComponent) (h' : D'.HasNoClosedComponent) :
    TangleDiagram.Iso (starredKinds (Skeleton.strands m) C) ((tangle D h).stack (tangle D' h'))
      (tangle (D'.stack D) (h'.stack h)) := by
  let g := Equiv.ofBijective _ (bijective_stackUnivalent D D')
  let e := Equiv.sumCongr (Equiv.prodCongr (stackVertex D D') (Equiv.refl (Fin 3))) g
  have hl (a : D.Ends) : e (Jacobi.Diagram.sumEquiv _ _ _ _ (.inl a)) = D'.stackEnd D (.inr a) := by
    rcases a with ⟨w, i⟩ | a
    exacts [rfl, (stackEnd_inr_inr D D' a).symm]
  have hr (a : D'.Ends) :
      e (Jacobi.Diagram.sumEquiv _ _ _ _ (.inr a)) = D'.stackEnd D (.inl a) := by
    rcases a with ⟨w, i⟩ | a
    exacts [rfl, (stackEnd_inl_inr D D' a).symm]
  refine ⟨stackVertex D D', g, Jacobi.Diagram.ext fun x => ?_, fun s => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨x, rfl⟩ := (Jacobi.Diagram.sumEquiv _ _ _ _).surjective x
    refine Eq.trans ?_ (Jacobi.Diagram.map_pair_apply e _ _).symm
    rcases x with a | a
    · refine (congrArg (D'.stack D).mate (hl a)).trans ((D'.mate_stack D (.inr a)).trans ?_)
      exact (hl _).symm.trans (congrArg e (Jacobi.Diagram.sum_pair_inl (graph D) (graph D') a).symm)
    · refine (congrArg (D'.stack D).mate (hr a)).trans ((D'.mate_stack D (.inl a)).trans ?_)
      exact (hr _).symm.trans (congrArg e (Jacobi.Diagram.sum_pair_inr (graph D) (graph D') a).symm)
  · rcases s with (c | c) | y
    · exact c.elim0
    · show placed (D'.stack D) (.inl (.inr c)) =
        ((placed D (.inl (.inr c))).map Sum.inl ++ (placed D' (.inl (.inr c))).map Sum.inr).map g
      simp only [placed, List.map_append, List.map_map]
      refine (congrArg (List.map _) (finRange_add _ _)).trans ((List.map_append ..).trans ?_)
      exact congrArg₂ (· ++ ·) (List.map_map ..) (List.map_map ..)
    · show (placed (D'.stack D) (.inr y)).Perm
        (((placed D (.inr y)).map Sum.inl ++ (placed D' (.inr y)).map Sum.inr).map g)
      refine (List.perm_ext_iff_of_nodup (nodup_placed _ _)
        ((((tangle D h).stack (tangle D' h')).legs_nodup (.inr y)).map g.injective)).2 fun a => ?_
      obtain ⟨a, rfl⟩ := g.surjective a
      refine mem_placed.trans (Iff.trans ?_ (List.mem_map_of_injective g.injective).symm)
      refine Iff.trans ?_ List.mem_append.symm
      rw [show g a = stackUnivalent D D' a from rfl, place_stackUnivalent]
      show _ ↔ a ∈ (placed D (.inr y)).map Sum.inl ∨ a ∈ (placed D' (.inr y)).map Sum.inr
      rcases a with a | a <;> simp [mem_placed]

/-- **Stacking agrees.**  The product of the proofs is the official one: the diagram whose points
come first along the strands is the second factor of the one and the first factor of the other. -/
theorem tangleEquiv_stackProduct {R : Type*} [CommRing R]
    (a b : StarredSpace R (Skeleton.strands m) C) :
    tangleEquiv R _ C (Canon.FiniteType.JacobiSpace.stackProduct a b) =
      TangleSpace.stack R _ starredKinds_strands (tangleEquiv R _ C b) (tangleEquiv R _ C a) := by
  refine LinearMap.congr_fun₂
    (f := Canon.FiniteType.JacobiSpace.stackProduct.compr₂ (tangleEquiv R _ C).toLinearMap)
    (g := ((TangleSpace.stack R _ starredKinds_strands).compl₁₂ (tangleEquiv R _ C).toLinearMap
      (tangleEquiv R _ C).toLinearMap).flip)
    (JacobiModule.linearMap_ext fun D h => JacobiModule.linearMap_ext fun D' h' => ?_) a b
  simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, Canon.FiniteType.JacobiSpace.stackProduct_mk, tangleEquiv_mk]
  refine (TangleSpace.of_iso (k := R) (iso_stack D' D h' h)).trans ?_
  exact (TangleSpace.stack_of_of R _ starredKinds_strands _ _).symm

end Published3.Links.Jacobi

end
