import Canon.GaussDiagram.StateCurve
import Canon.Lemmas.GaussDiagram.DoubledCurve
import Mathlib.Data.ZMod.Basic

/-!
# The components of the curve of a state

The graph `GaussDiagramB.curveGraph` has `GaussDiagramB.stateCircles` components.  This file holds
no notion.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The class of a point of the curve: the class of a free end under arcs and strands, or a bare
circle. -/
def curveClass (D : GaussDiagramB n) (s : D.State) : D.CurvePoint →
    Quot (fun x y : (Fin D.arrows × Bool) × Bool => D.arcPerm x = y ∨ D.doublePerm s x = y) ⊕
      {i : Fin n // (D.circle i).length = 0}
  | .inl x => .inl (Quot.mk _ x)
  | .inr (.inl e) => .inl (Quot.mk _ (e, true))
  | .inr (.inr p) => .inr p.1

/-- A step along the curve stays in one class. -/
theorem curveClass_eq_of_curveStep (D : GaussDiagramB n) (s : D.State) {u v : D.CurvePoint}
    (h : D.curveStep s u v) : D.curveClass s u = D.curveClass s v := by
  rcases u with x | e | p <;> rcases v with y | f | q <;> simp only [curveStep] at h
  · exact congrArg Sum.inl (Quot.sound (Or.inr h))
  · rcases h with rfl | rfl
    · rfl
    · exact congrArg Sum.inl (Quot.sound (r := fun x y => D.arcPerm x = y ∨ D.doublePerm s x = y)
        (Or.inl (show D.arcPerm (f, true) = (D.next f, false) from rfl))).symm
  · exact congrArg Sum.inr h.1

/-- The components of the curve are counted by `GaussDiagramB.stateCircles`. -/
theorem natCard_connectedComponent_curveGraph (D : GaussDiagramB n) (s : D.State) :
    Nat.card (D.curveGraph s).ConnectedComponent = D.stateCircles s := by
  have hcls : ∀ {u v}, (D.curveGraph s).Adj u v → D.curveClass s u = D.curveClass s v := by
    intro u v h
    rcases ((SimpleGraph.fromRel_adj (D.curveStep s) u v).1 h).2 with h | h
    · exact D.curveClass_eq_of_curveStep s h
    · exact (D.curveClass_eq_of_curveStep s h).symm
  have hne : ∀ x, D.doublePerm s x ≠ x := by
    rintro ⟨⟨c, b⟩, b'⟩ h
    have h' := congrArg (fun y : (Fin D.arrows × Bool) × Bool => y.1.2) h
    simp [doublePerm] at h'
  have hreach : ∀ {x y}, (D.arcPerm x = y ∨ D.doublePerm s x = y) →
      (D.curveGraph s).Reachable (.inl x) (.inl y) := by
    rintro x y (rfl | rfl)
    · obtain ⟨e, b⟩ := x
      have hstep : ∀ f, (D.curveGraph s).Reachable (.inl (f, true)) (.inl (D.next f, false)) :=
        fun f => (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj (D.curveStep s) _ (.inr (.inl f))).2
          ⟨Sum.inl_ne_inr, Or.inl (Or.inl rfl)⟩)).trans
          (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj (D.curveStep s) _ _).2
            ⟨Sum.inr_ne_inl, Or.inr (Or.inr rfl)⟩))
      cases b
      · simpa [arcPerm] using (hstep (D.next.symm e)).symm
      · exact hstep e
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj (D.curveStep s) _ _).2
        ⟨fun h => hne x (Sum.inl.inj h).symm, Or.inl rfl⟩)
  have hwalk : ∀ {u v}, (D.curveGraph s).Walk u v → D.curveClass s u = D.curveClass s v := by
    intro u v w
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hcls h).trans ih
  let F : (D.curveGraph s).ConnectedComponent ≃
      Quot (fun x y : (Fin D.arrows × Bool) × Bool => D.arcPerm x = y ∨ D.doublePerm s x = y) ⊕
        {i : Fin n // (D.circle i).length = 0} :=
    { toFun := SimpleGraph.ConnectedComponent.lift (D.curveClass s) fun _ _ w _ => hwalk w
      invFun := Sum.elim
        (Quot.lift (fun x => SimpleGraph.connectedComponentMk _ (.inl x)) fun _ _ h =>
          SimpleGraph.ConnectedComponent.sound (hreach h))
        fun i => SimpleGraph.connectedComponentMk _ (.inr (.inr (i, 0)))
      left_inv := fun c => by
        refine SimpleGraph.ConnectedComponent.ind (fun u => ?_) c
        rcases u with x | e | ⟨i, a⟩
        · rfl
        · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
            ((SimpleGraph.fromRel_adj (D.curveStep s) _ _).2 ⟨Sum.inl_ne_inr, Or.inl (Or.inl rfl)⟩))
        · refine SimpleGraph.ConnectedComponent.sound ?_
          by_cases ha : a = 0
          · rw [ha]
          · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj (D.curveStep s) _ _).2
              ⟨fun h => ha (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))).symm, ?_⟩)
            have : ∀ a : ZMod 3, a ≠ 0 → a = 0 + 1 ∨ 0 = a + 1 := by decide
            exact (this a ha).imp (fun h => ⟨rfl, h⟩) fun h => ⟨rfl, h⟩
      right_inv := fun c => by
        rcases c with c | i
        · exact Quot.inductionOn c fun _ => rfl
        · rfl }
  have h := D.two_mul_natCard_quot_eq_numCycles s
  rw [Nat.card_congr F, Nat.card_sum, Nat.card_eq_fintype_card (α := {i : Fin n // _}),
    Fintype.card_subtype]
  unfold stateCircles
  rw [← h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

end GaussDiagramB
