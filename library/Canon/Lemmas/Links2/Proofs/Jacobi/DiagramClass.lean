/-
The class of a Jacobi diagram that may have closed components.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces
import Canon.Published2.JacobiDiagram.DiagramClass

/-!
# The class of a Jacobi diagram with closed components

Both the proofs and the official definition give a class to every Jacobi diagram, which is zero if
the diagram has a closed component. The two classes agree.

## Main definitions

* `Published2.Links.Jacobi.toListed`: a numbered diagram as an official diagram.

## Main statements

* `Published2.Links.Jacobi.tangleSpaceEquiv_cls`: the classes of a diagram.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type} (D : JacobiDiagram X C)

open Classical in
/-- The univalent vertices of a numbered diagram at a site: the points on a component of the
skeleton in their order, or the legs of a colour. -/
def tips : X.Component ⊕ C → List (Tip D) :=
  Sum.elim (fun x => List.ofFn fun p => .inl ⟨x, p⟩)
    fun c => (Finset.univ.filter fun j => D.colour j = c).toList.map .inr

variable {D} in
theorem mem_tips {s : X.Component ⊕ C} {a : Tip D} : a ∈ tips D s ↔ site D a = s := by
  rcases s with x | c <;> rcases a with ⟨y, p⟩ | j
  · exact List.mem_ofFn.trans ⟨by rintro ⟨_, ⟨⟩⟩; rfl, by rintro ⟨⟩; exact ⟨p, rfl⟩⟩
  all_goals simp [tips, site]

/-- A numbered diagram, with or without closed components, with the lists of its univalent
vertices. -/
def toListed : ListedDiagram (X.Component ⊕ C) :=
  .mk (Fin D.numVertices) (Tip D) (graph D) (tips D)
    (by
      rintro (x | c)
      · exact List.nodup_ofFn.2 fun p q h => by simpa using h
      · exact (Finset.nodup_toList _).map Sum.inr_injective)
    (fun _ _ hs _ ha ha' => hs ((mem_tips.1 ha).symm.trans (mem_tips.1 ha')))
    fun a => ⟨_, mem_tips.2 rfl⟩

theorem hasNoClosedComponent_toListed :
    Published2.JacobiDiagram.HasNoClosedComponent (toListed D).graph ↔ D.HasNoClosedComponent :=
  (hasNoClosedComponent_iff_linked (G := graph D) (.refl _) (.refl _) fun a => by
    have : ∀ a : D.Ends, halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) a = a := by
      rintro (⟨v, i⟩ | l) <;> rfl
    exact (congrArg D.mate (this a)).trans (this _).symm).symm

/-- **The class of a Jacobi diagram** in the proofs is its official class, for every diagram on a
skeleton with coloured legs. Both are zero if the diagram has a closed component. -/
theorem tangleSpaceEquiv_cls (R : Type*) [CommRing R] :
    tangleSpaceEquiv R X C (JacobiSpace.cls R D) =
      Published2.JacobiDiagram.diagramClass R _ (toListed D) := by
  by_cases h : D.HasNoClosedComponent
  · rw [JacobiSpace.cls_of h, Published2.JacobiDiagram.diagramClass,
      dif_pos ((hasNoClosedComponent_toListed D).2 h)]
    exact tangleSpaceEquiv_mk R (matchingToTangle D h) h
  · rw [Published2.JacobiDiagram.diagramClass, dif_neg (mt (hasNoClosedComponent_toListed D).1 h),
      JacobiSpace.cls, JacobiSpace.classMap_single_of_not h, map_zero]

end Published2.Links.Jacobi
