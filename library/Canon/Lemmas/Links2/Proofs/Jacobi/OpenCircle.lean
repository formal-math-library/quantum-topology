import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.OpenCircle
import Canon.Published2.JacobiDiagram.OpenCircle

/-!
# Opening one of several circles

The proofs on the loop expansion open the circle at a site `x` when every other component of the
skeleton is a circle as well, between two skeletons that are named separately.  This is the
official isomorphism `Published2.JacobiDiagram.openCircle`, for skeletons of circles alone.

## Main results

* `Published2.Links.Jacobi.isOpening_iff`: the pairs of skeletons for which the proofs open a
  circle.
* `Published2.Links.Jacobi.openCircle_eq`: the two ways of opening a circle agree.
-/

noncomputable section

namespace Published2.Links.Jacobi

open _root_.Jacobi TangleSpace
open SkeinStructure.LoopExpansion (IsOpening)

variable {S : Type} [DecidableEq S] {x : S}

/-- **The pairs of skeletons for which the proofs open a circle**: the second consists of circles,
and the first is obtained from it by cutting the circle at `x`. -/
theorem isOpening_iff {κ κ' : S → SiteKind} :
    IsOpening x κ κ' ↔
      (∀ t, κ' t = SiteKind.circle) ∧ κ = Function.update κ' x SiteKind.interval := by
  constructor
  · intro h
    refine ⟨fun t => ?_, funext fun t => ?_⟩
    · by_cases ht : t = x
      · exact ht ▸ h.circle
      · exact (h.others t ht).2
    · by_cases ht : t = x
      · subst ht
        rw [Function.update_self, h.strand]
      · rw [Function.update_of_ne ht, (h.others t ht).1, (h.others t ht).2]
  · rintro ⟨h, rfl⟩
    exact ⟨Function.update_self .., h x, fun t ht => ⟨by rw [Function.update_of_ne ht, h t], h t⟩⟩

/-- **Opening one of several circles** in the proofs on the loop expansion is the official
isomorphism, for every skeleton of circles. -/
theorem openCircle_eq (k : Type*) [CommRing k] [Invertible (2 : k)] {κ : S → SiteKind}
    (h : IsOpening x (Function.update κ x SiteKind.interval) κ) :
    SkeinStructure.LoopExpansion.openCircle k h =
      (JacobiDiagram.openCircle k κ x h.circle fun t ht => .inl (h.others t ht).2).toLinearMap :=
  hom_ext fun D => (SkeinStructure.LoopExpansion.openCircle_of h D).trans
    (JacobiDiagram.cutCircle_of h.circle h.strand (fun t ht => .inl (h.others t ht).2)
      (fun _ ht => Function.update_of_ne ht _ κ) D).symm

end Published2.Links.Jacobi

end
