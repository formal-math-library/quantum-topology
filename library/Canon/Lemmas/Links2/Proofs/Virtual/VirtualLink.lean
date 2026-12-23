import Canon.Lemmas.SharedLemmasB.Proofs.VirtualLinks

/-!
# Virtual links

Both `VirtualLink` and `Canon.VirtualLink` are the Gauss diagrams on several oriented circles up to
the Reidemeister moves.  The diagrams `LinkGaussDiagram` and `Canon.GaussDiagram` differ in how they
mark the ends of an arrow and write its sign, and the moves in how they compare two diagrams.

## Main results

* `Published2.Links.Virtual.gaussDiagramEquiv`: the Gauss diagrams are the same.
* `Published2.Links.Virtual.eqvGen_move_iff`: two Gauss diagrams are joined by moves in one sense
  exactly when they are joined by moves in the other.
* `Published2.Links.Virtual.virtualLinkEquiv`: the virtual links are the same.
* `Published2.Links.Virtual.isKnot_virtualLinkEquiv_iff`: so are those on one circle.
-/

open SharedLemmasB GaussDiagramB

namespace Published2.Links.Virtual

/-- The official Gauss diagrams on several circles are those of `Canon.GaussDiagram`: the arrows,
the order of their ends on the circles, and the circles without ends are kept.  The tail of the
arrow `a` is `(a, false)` in the official diagram and `(a, true)` in the other, and its sign `1` or
`-1` is written there as `true` or `false`. -/
def gaussDiagramEquiv : LinkGaussDiagram ≃ Canon.GaussDiagram where
  toFun A := successorForm A
  invFun G := ⟨G.numArrows, (endFlip G.numArrows).symm.permCongr G.next,
    fun a => if G.isPositive a then 1 else -1, G.numEmptyCircles⟩
  left_inv A := successorForm_injective <| by
    simp only [successorForm, Canon.GaussDiagram.mk.injEq, heq_eq_eq, true_and]
    exact ⟨Equiv.ext fun x => by simp, funext fun a => by simp⟩
  right_inv G := by
    obtain ⟨m, k, f, s⟩ := G
    simp only [successorForm, Canon.GaussDiagram.mk.injEq, heq_eq_eq, true_and]
    exact ⟨Equiv.ext fun x => by simp, funext fun a => by simp⟩

/-- Two official Gauss diagrams are joined by moves exactly when the corresponding diagrams are
virtually equivalent in the sense of `Canon.GaussDiagram.IsVirtuallyEquivalent`. -/
theorem eqvGen_move_iff {A B : LinkGaussDiagram} :
    Relation.EqvGen LinkGaussDiagram.Move A B ↔
      (gaussDiagramEquiv A).IsVirtuallyEquivalent (gaussDiagramEquiv B) := by
  obtain ⟨e, he⟩ := exists_virtualLink_equiv
  refine Quot.eq.symm.trans ((e.injective.eq_iff (a := .mk _ A) (b := .mk _ B)).symm.trans ?_)
  rw [he, he]
  exact Quotient.eq

/-- **Virtual links agree**: the official virtual links are those of `Canon.VirtualLink`.  The class
of a Gauss diagram is sent to the class of the corresponding diagram. -/
def virtualLinkEquiv : VirtualLink ≃ Canon.VirtualLink where
  toFun := Quot.lift (fun A => (gaussDiagramEquiv A).toVirtualLink) fun _ _ h =>
    Quotient.sound (eqvGen_move_iff.1 (.rel _ _ h))
  invFun := Quotient.lift (fun G => Quot.mk _ (gaussDiagramEquiv.symm G)) fun G H h =>
    Quot.eq.2 (eqvGen_move_iff.2 (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  left_inv := by
    rintro ⟨A⟩
    exact congrArg (Quot.mk _) (gaussDiagramEquiv.symm_apply_apply A)
  right_inv v := by
    induction v using Quotient.inductionOn with | _ G =>
    exact congrArg Canon.GaussDiagram.toVirtualLink (gaussDiagramEquiv.apply_symm_apply G)

@[simp]
theorem virtualLinkEquiv_mk (A : LinkGaussDiagram) :
    virtualLinkEquiv (Quot.mk _ A) = (gaussDiagramEquiv A).toVirtualLink :=
  rfl

/-- A virtual link is a virtual knot in the sense of `Canon.VirtualLink.IsKnot` exactly when it is
the class of an official Gauss diagram on one circle. -/
theorem isKnot_virtualLinkEquiv_iff {v : VirtualLink} :
    (virtualLinkEquiv v).IsKnot ↔
      ∃ A : LinkGaussDiagram, (Quot.mk _ A : VirtualLink) = v ∧ A.numCircles = 1 := by
  refine (gaussDiagramEquiv.exists_congr fun A => and_congr ?_ ?_).symm
  · exact (virtualLinkEquiv.injective.eq_iff (a := Quot.mk _ A)).symm
  · exact iff_of_eq (congrArg (· = 1) (numCircles_successorForm A).symm)

end Published2.Links.Virtual
