import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.Links3.Diagram.PartialResolution
import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Canon.Published3.Diagram.MixedSign
import Canon.Published3.Diagram.SameComponent

/-!
# Components, mixed signs and partial resolutions of codes

For a planar code `Canon.UnorientedDiagram` and the official code read from it, whose darts are the
slots, the relation of lying on one component, the mixed signs of the crossings and the partial
resolutions agree.

## Main results

* `Published3.Links.PartialResolution.sameComponent_iff`: lying on one component.
* `Published3.Links.PartialResolution.mixedSign_eq`: mixed signs.
* `Published3.Links.PartialResolution.pairing_eq`, `resolve_eq`: how a partial resolution joins the
  ends of strands at the crossings.
* `Published3.Links.PartialResolution.numResolvedComponents_eq`: their numbers of components.
-/

namespace Published3.Links.PartialResolution

open Diagram Diagram.PD Published3.PartialResolution

/-- The two ways to generate an equivalence relation by two maps agree. -/
private theorem generatedSetoid_eq {α : Type*} (f g : α → α) :
    Canon.generatedSetoid f g = StateCircles.circleSetoid f g := by
  simp only [Canon.generatedSetoid, StateCircles.circleSetoid, eq_comm]

section Unoriented

variable (D : Canon.UnorientedDiagram) (h : D.IsPlanar)

/-- **Lying on one component** is the same relation on the slots of a planar code and on the darts
of the official code read from it. -/
theorem sameComponent_iff (x y : Fin D.numCrossings × Fin 4) :
    D.componentSetoid x y ↔ sameComponent (ofUnoriented D h) x y := by
  rw [Canon.UnorientedDiagram.componentSetoid, generatedSetoid_eq]
  rfl

/-- **Partial resolutions**: the choice of one of the three pairings of the slots at each crossing
joins them as the official partial resolution with the same numbers joins the darts. -/
theorem resolve_eq (v : Fin D.numCrossings → Fin 3) (x : Fin D.numCrossings × Fin 4) :
    D.resolve v x = join (ofUnoriented D h) v x := by
  obtain ⟨c, s⟩ := x
  by_cases hv : v c = 2
  · refine Eq.trans ?_ (if_pos hv).symm
    have key : ∀ i : Fin 4, Canon.UnorientedDiagram.pairing 2 i = i + 2 := by decide
    exact congrArg (Prod.mk c) ((congrArg (Canon.UnorientedDiagram.pairing · s) hv).trans (key s))
  · refine Eq.trans ?_ (if_neg hv).symm
    refine Eq.trans ?_ ((ofUnoriented D h).smooth_apply _ c s).symm
    have key : ∀ (b : Fin 3) (i : Fin 4), b ≠ 2 → Canon.UnorientedDiagram.pairing b i =
        if (decide (i = 1 ∨ i = 3) == true) = decide (b = 1) then i + 1 else i - 1 := by decide
    exact congrArg (Prod.mk c) (key (v c) s hv)

/-- **The three pairings** of the four slots at a crossing are the three ways in which the official
partial resolution joins its darts. -/
theorem pairing_eq (v : Fin D.numCrossings → Fin 3) (c : Fin D.numCrossings) (s : Fin 4) :
    (c, Canon.UnorientedDiagram.pairing (v c) s) = join (ofUnoriented D h) v (c, s) :=
  resolve_eq D h v (c, s)

/-- **The components of a partial resolution** are as many, the free circles added. -/
theorem numResolvedComponents_eq (v : Fin D.numCrossings → Fin 3) :
    numResolvedComponents (ofUnoriented D h) v = D.resolveCircles v + D.numFreeCircles := by
  have hr : join (ofUnoriented D h) v = D.resolve v :=
    funext fun x => (resolve_eq D h v x).symm
  have hc := numCycles_mul_eq (α := (ofUnoriented D h).edgePerm)
    (τ := (join_involutive (ofUnoriented D h) v).toPerm) (ofUnoriented D h).edge_edge
      (ofUnoriented D h).edge_ne (join_involutive (ofUnoriented D h) v) fun x hx =>
        Canon.UnorientedDiagram.pairing_ne (v x.1) x.2
          (congrArg Prod.snd ((resolve_eq D h v x).trans hx))
  refine (Published3.PartialResolution.numResolvedComponents_eq (ofUnoriented D h) v).trans ?_
  refine (congrArg (· / 2 + D.numFreeCircles) hc).trans (congrArg (· + D.numFreeCircles) ?_)
  refine (Nat.mul_div_cancel_left _ two_pos).trans ?_
  rw [Canon.UnorientedDiagram.resolveCircles, generatedSetoid_eq, ← hr]
  rfl

end Unoriented

/-- **Mixed signs** agree on a planar code and the official code read from it. -/
theorem mixedSign_eq (D : Canon.LinkDiagram) (h : D.IsPlanar) (c : Fin D.numCrossings) :
    D.mixedSign c =
      mixedSign (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) c := by
  have hm : (ofUnoriented D.toUnorientedDiagram h).IsMixedCrossing c ↔
      ¬ D.componentSetoid (c, 0) (c, 1) := by
    rw [sameComponent_iff _ h]
    refine not_congr (Sum.inl_injective.eq_iff.trans (Quotient.eq.trans ?_))
    exact ⟨Setoid.symm' _, Setoid.symm' _⟩
  by_cases hc : D.componentSetoid (c, 0) (c, 1)
  · exact (if_pos hc).trans (if_neg fun h' => hm.1 h' hc).symm
  · exact (if_neg hc).trans ((sign_ofLinkOrientation D h c).symm.trans (if_pos (hm.2 hc)).symm)

end Published3.Links.PartialResolution
