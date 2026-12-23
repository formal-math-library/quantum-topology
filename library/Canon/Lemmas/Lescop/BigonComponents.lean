/-
The components of a diagram with one strand pushed across another.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Lescop.PotentialBigon

/-!
# Components under a second Reidemeister move

When a strand is pushed across another one, the components of the diagram correspond to those of
the new diagram.

## Main results

* `Lescop.bigonComponentMap_bijective`
-/

noncomputable section

namespace Lescop

open Diagram Diagram.PD LinkPoly

/-- Passing straight through crossings stays on one component. -/
theorem componentOf_eq_of_exits {D : PD} {cs : List D.Crossing} {z w : D.Dart}
    (h : D.Exits cs z w) : D.componentOf z = D.componentOf w := by
  induction h with
  | done => rfl
  | step _ _ ih => rw [← ih, D.componentOf_edge, D.componentOf_opp]

variable {D : PD} {x y : D.Dart} (ov : Bool) (hxy : x ≠ y)
  (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y))

/-- The component of the new diagram that a component of the old one becomes. -/
def bigonComponentMap : D.Component → (D.insertBigon x y ov hxy hface).Component :=
  Sum.elim
    (Quotient.lift
      (fun d => (D.insertBigon x y ov hxy hface).componentOf (liftDart (liftDart d)))
      fun a b hab => D.eq_of_componentOf_eq
        (fun d => (D.insertBigon x y ov hxy hface).componentOf (liftDart (liftDart d)))
        (fun d => by
          refine ((componentOf_eq_of_exits (insertBigon_exits
            [(Fin.last D.numCrossings).castSucc, Fin.last (D.numCrossings + 1)]
            (by simp) (by simp) (fun c => by simp [Fin.castSucc_ne_last]) d)).symm.trans ?_)
          exact PD.componentOf_edge _ _)
        (fun d => PD.componentOf_opp (D.insertBigon x y ov hxy hface) (liftDart (liftDart d)))
        ((D.componentOf_eq_iff_rel a b).2 hab))
    (D.insertBigon x y ov hxy hface).loopComponent

/-- The strand of `x` at the darts `0` and `1` of the two new crossings, and that of `y` at the
other two. -/
theorem componentOf_bigon :
    let D' := D.insertBigon x y ov hxy hface
    D'.componentOf (Fin.last (D.numCrossings + 1), 0) =
        D'.componentOf (liftDart (liftDart x)) ∧
      D'.componentOf (liftDart (Fin.last D.numCrossings, 1)) =
        D'.componentOf (liftDart (liftDart x)) ∧
      D'.componentOf (Fin.last (D.numCrossings + 1), 1) =
        D'.componentOf (liftDart (liftDart y)) ∧
      D'.componentOf (liftDart (Fin.last D.numCrossings, 0)) =
        D'.componentOf (liftDart (liftDart y)) := by
  intro D'
  have h0 : D'.componentOf (Fin.last (D.numCrossings + 1), 0) =
      D'.componentOf (liftDart (liftDart x)) :=
    (D'.componentOf_edge _).symm.trans
      (congrArg D'.componentOf (insertBigon_edge_last_zero D x y ov hxy hface))
  have h1 : D'.componentOf (Fin.last (D.numCrossings + 1), 1) =
      D'.componentOf (liftDart (liftDart y)) :=
    (D'.componentOf_edge _).symm.trans
      (congrArg D'.componentOf (insertBigon_edge_last_one D x y ov hxy hface))
  refine ⟨h0, ?_, h1, ?_⟩
  · refine ((D'.componentOf_edge _).symm.trans
      (congrArg D'.componentOf (insertBigon_edge_inner_one D x y ov hxy hface))).trans ?_
    exact (D'.componentOf_opp (Fin.last (D.numCrossings + 1), 0)).trans h0
  · refine ((D'.componentOf_edge _).symm.trans
      (congrArg D'.componentOf (insertBigon_edge_inner_zero D x y ov hxy hface))).trans ?_
    exact (D'.componentOf_opp (Fin.last (D.numCrossings + 1), 1)).trans h1

theorem bigonComponentMap_bijective : Function.Bijective (bigonComponentMap ov hxy hface) := by
  rw [Fintype.bijective_iff_surjective_and_card, PD.card_component, PD.card_component]
  refine ⟨?_, (insertBigon_erasesVia (Or.inl rfl)).numComponents_eq
    (by simp [Fin.castSucc_ne_last])⟩
  obtain ⟨hq0, hp1, hq1, hp0⟩ := componentOf_bigon ov hxy hface
  intro a
  rcases PD.exists_eq_componentOf_or_loopComponent _ a with ⟨⟨c, i⟩, rfl⟩ | ⟨k, rfl⟩
  · have hopp : ∀ j, (D.insertBigon x y ov hxy hface).componentOf (c, j + 2) =
        (D.insertBigon x y ov hxy hface).componentOf (c, j) :=
      fun j => PD.componentOf_opp (D.insertBigon x y ov hxy hface) (c, j)
    suffices h : (∃ b, bigonComponentMap ov hxy hface b =
          (D.insertBigon x y ov hxy hface).componentOf (c, 0)) ∧
        ∃ b, bigonComponentMap ov hxy hface b =
          (D.insertBigon x y ov hxy hface).componentOf (c, 1) by
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 0 + 2 ∨ i = 1 + 2 := by
        revert i
        decide
      exacts [h.1, h.2, (hopp 0).symm ▸ h.1, (hopp 1).symm ▸ h.2]
    induction c using Fin.lastCases with
    | last => exact ⟨⟨D.componentOf x, hq0.symm⟩, ⟨D.componentOf y, hq1.symm⟩⟩
    | cast c =>
      induction c using Fin.lastCases with
      | last => exact ⟨⟨D.componentOf y, hp0.symm⟩, ⟨D.componentOf x, hp1.symm⟩⟩
      | cast c => exact ⟨⟨D.componentOf (c, 0), rfl⟩, ⟨D.componentOf (c, 1), rfl⟩⟩
  · exact ⟨D.loopComponent k, rfl⟩

end Lescop

end
