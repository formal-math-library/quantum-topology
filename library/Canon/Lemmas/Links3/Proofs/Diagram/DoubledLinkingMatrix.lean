import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.Diagram.DiagramLinkingNumber

/-!
# The doubled linking matrix of a diagram

For a code `Canon.LinkDiagram` the matrix `doubledLinkingMatrix` sums the signs of all crossings
between two components; it is doubled so that it is integral for virtual codes as well. The
official linking matrix `Diagram.PD.linkingMatrix` of a planar diagram counts only the crossings at
which one component passes over the other. On planar codes the first is twice the second. The
comparison needs planarity: a virtual code can have a doubled matrix with an odd entry.

## Main results

* `Published3.Links.DoubledLinkingMatrix.doubledLinkingMatrix_toLinkDiagram`: for an official
  oriented code and its translation.
* `Published3.Links.DoubledLinkingMatrix.exists_doubledLinkingMatrix_eq`: for all planar codes.
* `Published3.Links.DoubledLinkingMatrix.exists_doubledLinkingMatrix_eq_one`: a virtual code with
  the entry `1`.
-/

open Diagram.PD

namespace Published3.Links.DoubledLinkingMatrix

/-- The official linking number of two components of a planar diagram does not depend on their
order. -/
theorem linking_comm (P : Diagram.PD) (o : P.Orientation) (a b : P.Component) :
    P.linking o a b = P.linking o b a :=
  P.isPlanar.sum_sign_comm o (fun d => P.componentOf d = a) (fun d => P.componentOf d = b)
    (fun d => by rw [P.componentOf_edge]) (fun d => by rw [P.componentOf_opp])
    (fun d => by rw [P.componentOf_edge]) (fun d => by rw [P.componentOf_opp])

/-- **The linking matrices agree.** The doubled linking matrix of the translation of an official
oriented code is twice the official linking matrix. -/
theorem doubledLinkingMatrix_toLinkDiagram (P : Diagram.PD) (o : P.Orientation)
    (a b : P.Component) :
    (P.toLinkDiagram o).doubledLinkingMatrix (P.componentEquiv o a) (P.componentEquiv o b) =
      2 * P.linkingMatrix o a b := by
  rw [P.doubledLinkingMatrix_of_componentEquiv (P.componentEquiv_componentOf_dart o),
    linking_comm P o a b, ← two_mul]
  rfl

/-- **The linking matrices agree.** The components of a planar oriented code correspond to those of
the official code read from it, the component through a slot to the component through the dart with
the same name and the free circles to the loops, and the doubled linking matrix of the code is
twice the official linking matrix. -/
theorem exists_doubledLinkingMatrix_eq (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    ∃ e : (ofUnoriented D.toUnorientedDiagram h).Component ≃ D.Component,
      (∀ x : Fin D.numCrossings × Fin 4,
        e ((ofUnoriented D.toUnorientedDiagram h).componentOf x) = D.componentOf x) ∧
      (∀ k, e ((ofUnoriented D.toUnorientedDiagram h).loopComponent k) = Sum.inr k) ∧
      ∀ a b, D.doubledLinkingMatrix (e a) (e b) =
        2 * (ofUnoriented D.toUnorientedDiagram h).linkingMatrix (ofLinkOrientation D h) a b := by
  classical
  obtain ⟨e, ⟨he, hk⟩, -⟩ := existsUnique_component_equiv_ofUnoriented D.toUnorientedDiagram h
  have h₁ : ∀ c : Fin D.numCrossings, D.componentAt (c, true) =
      e ((ofUnoriented D.toUnorientedDiagram h).overComponent c) := fun c => by
    refine Eq.trans ?_ (he (c, 1)).symm
    cases hp : D.isPositive c
    · simp [Canon.LinkDiagram.componentAt, Canon.LinkDiagram.inSlot, hp]
    · simp only [Canon.LinkDiagram.componentAt, Canon.LinkDiagram.inSlot, hp, if_true]
      exact D.componentOf_opposite (c, 1)
  have h₀ : ∀ c : Fin D.numCrossings, D.componentAt (c, false) =
      e ((ofUnoriented D.toUnorientedDiagram h).underComponent c) := fun c => (he (c, 0)).symm
  refine ⟨e, he, hk, fun a b => ?_⟩
  have key : D.doubledLinkingMatrix (e a) (e b) =
      (ofUnoriented D.toUnorientedDiagram h).linking (ofLinkOrientation D h) a b +
        (ofUnoriented D.toUnorientedDiagram h).linking (ofLinkOrientation D h) b a := by
    simp only [linking, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun (c : Fin D.numCrossings) _ => ?_
    rw [h₀, h₁, sign_ofLinkOrientation]
    simp only [e.apply_eq_iff_eq, mul_add, mul_ite, mul_one, mul_zero]
  rw [key, linking_comm _ _ a b, ← two_mul]
  rfl

/-- **Virtual codes.** Two components of a virtual code can have the entry `1`, which is not twice
an integer, so the comparison with the official linking matrix is confined to planar codes. -/
theorem exists_doubledLinkingMatrix_eq_one :
    ∃ (D : Canon.LinkDiagram) (x y : D.Component), D.doubledLinkingMatrix x y = 1 := by
  obtain ⟨D, x, y, h, hD⟩ := exists_linkingNumber_eq_half
  have h2 := two_mul_linkingNumber_eq h
  rw [hD] at h2
  norm_num at h2
  exact ⟨D, x, y, by exact_mod_cast h2.symm⟩

end Published3.Links.DoubledLinkingMatrix
