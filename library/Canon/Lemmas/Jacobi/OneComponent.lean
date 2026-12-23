import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.Product
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.UnionAt

/-!
# Diagrams on a skeleton with one component

A Jacobi diagram on a skeleton with one component, an interval or a circle numbered by `Fin 1`,
gives a diagram on the Wilson loop when the component is closed up. This is a linear map from the
space of diagrams on the component to the space of closed diagrams, and it sends the connected
sum of a closed diagram with the empty diagram back to the closed diagram. So the connected sum
with the empty diagram of a non-zero class of closed diagrams is not zero.

## Main results

* `Jacobi.TangleSpace.closeUp`: closing up the component.
* `Jacobi.TangleSpace.closeUp_connSum_empty`: closing up after a connected sum with the empty
  diagram gives back the closed diagram.
* `Jacobi.TangleSpace.connSum_empty_ne_zero`: the connected sum of a non-zero class with the
  empty diagram is not zero.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

/-- The diagram on the Wilson loop with the graph and the legs of a diagram on one component. -/
def closeUp (D : TangleDiagram (Fin 1)) : TangleDiagram Unit where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun _ => D.legs 0
  legs_nodup := fun _ => D.legs_nodup 0
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => by
    obtain ⟨s, hs⟩ := D.legs_cover l
    exact ⟨(), by rwa [Subsingleton.elim s 0] at hs⟩
  linked_leg := D.linked_leg

/-- Identified diagrams on one component, an interval or a circle, are identified once the
component is closed up. -/
theorem Iso.closeUp {κ : Fin 1 → SiteKind}
    (hκ : κ 0 = SiteKind.interval ∨ κ 0 = SiteKind.circle) {D E : TangleDiagram (Fin 1)}
    (h : Iso κ D E) : Iso (fun _ : Unit => SiteKind.circle) D.closeUp E.closeUp := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine ⟨f, g, hg, fun _ => ?_⟩
  have h0 := hl 0
  rcases hκ with hκ | hκ
  · rw [hκ] at h0
    change (E.legs 0).IsRotated ((D.legs 0).map g)
    rw [show E.legs 0 = (D.legs 0).map g from h0]
  · rw [hκ] at h0
    exact h0

/-- The connected sum of a closed diagram with the empty diagram on one component, closed up, is
the closed diagram. -/
theorem iso_closeUp_unionAt_empty (D : TangleDiagram Unit) :
    Iso (fun _ : Unit => SiteKind.circle) D (unionAt (0 : Fin 1) D (empty (Fin 1))).closeUp := by
  have key : ∀ z : HalfEdge D.V D.L,
      halfEdgeEquiv (Equiv.sumEmpty D.V Empty).symm (Equiv.sumEmpty D.L Empty).symm z
        = Diagram.sumEquiv D.V Empty D.L Empty (Sum.inl z) := by
    rintro (⟨e, i⟩ | l) <;> rfl
  refine Iso.of_pair (D := D) (E := (unionAt (0 : Fin 1) D (empty (Fin 1))).closeUp)
    (Equiv.sumEmpty D.V Empty).symm (Equiv.sumEmpty D.L Empty).symm (fun x => ?_) (fun t => ?_)
  · exact ((congrArg _ (key x)).trans
      (unionAt_pair_inl (0 : Fin 1) D (empty (Fin 1)) x)).trans (key _).symm
  · exact SiteKind.SameLegs.of_eq _
      ((unionAt_legs_self (0 : Fin 1) D (empty (Fin 1))).trans (List.append_nil _))

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] (κ : Fin 1 → SiteKind)

/-- Closing up the component of a skeleton with one component, an interval or a circle: the
class of a diagram on the component goes to the class of the same diagram on the Wilson loop. -/
def closeUp (hκ : κ 0 = SiteKind.interval ∨ κ 0 = SiteKind.circle) :
    TangleSpace k κ →ₗ[k] ClosedSpace k :=
  lift (fun D => of k (fun _ : Unit => SiteKind.circle) D.closeUp)
    (fun _ _ h => of_iso (h.closeUp hκ))
    (fun D v _ _ hij => of_swapSlots D.closeUp v hij)
    (fun D _ _ hD hvw => of_ihx D.closeUp hD hvw)
    (fun D s l₁ l₂ p q hpq _ hl =>
      of_stu D.closeUp (s := ()) (l₁ := l₁) (l₂ := l₂) hpq (Or.inr rfl)
        ((congrArg D.legs (Subsingleton.elim 0 s)).trans hl))
    (fun D s ℓ hs _ => by
      rw [Subsingleton.elim s 0] at hs
      rcases hκ with h | h <;> rw [h] at hs <;> exact absurd hs (by decide))

/-- Closing up the component sends the class of a diagram on the component to the class of the
closed-up diagram on the Wilson loop. -/
theorem closeUp_of (hκ : κ 0 = SiteKind.interval ∨ κ 0 = SiteKind.circle)
    (D : TangleDiagram (Fin 1)) :
    closeUp k κ hκ (of k κ D) = of k (fun _ : Unit => SiteKind.circle) D.closeUp :=
  lift_of _ _ _ _ _ _ D

variable [Invertible (2 : k)]

/-- Closing up the component after a connected sum with the empty diagram gives back the closed
diagram. -/
theorem closeUp_connSum_empty (hκ : κ 0 = SiteKind.interval ∨ κ 0 = SiteKind.circle)
    (x : ClosedSpace k) :
    closeUp k κ hκ (connSum k κ 0 hκ x (of k κ (empty (Fin 1)))) = x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    rw [connSum_of_of, closeUp_of]
    exact of_iso (iso_closeUp_unionAt_empty D)
  | hadd x y hx hy => simp [hx, hy]
  | hsmul r x hx => simp [hx]

/-- The connected sum of a non-zero class of closed diagrams with the empty diagram on one
component is not zero. -/
theorem connSum_empty_ne_zero (hκ : κ 0 = SiteKind.interval ∨ κ 0 = SiteKind.circle)
    {x : ClosedSpace k} (hx : x ≠ 0) : connSum k κ 0 hκ x (of k κ (empty (Fin 1))) ≠ 0 := by
  intro h
  apply hx
  rw [← closeUp_connSum_empty k κ hκ x, h, map_zero]

end TangleSpace

end Jacobi

end
