import Canon.Lemmas.Jacobi.Cabling.LapSort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The sum of the cables of a diagram on the circle: identified diagrams, AS and IHX

For a Jacobi diagram on the circle, the sum of the classes of its cables over all lifts of its
legs to the `n` sheets of the connected `n`-fold cover does not depend on the place where the list
of the legs is cut open: moving the first leg to the end of the list is made up for by lowering
its sheet by one. Hence identified diagrams have the same sum, and the sum respects the
antisymmetry and IHX relations, which do not touch the legs.
-/

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] (n : ℕ)

/-- Moving the first leg of the list to the end does not change the sum, over all lifts, of the
classes of the diagrams with the legs sorted by sheets. -/
theorem sum_of_setLegs_lapSort_cons (D : TangleDiagram Unit) {a : D.L} {l : List D.L}
    (h : (a :: l).Perm (D.legs ())) :
    ∑ f : D.L → Fin n,
        of k (fun _ : Unit => SiteKind.circle) (D.setLegs () (lapSort f (a :: l))) =
      ∑ f : D.L → Fin n,
        of k (fun _ : Unit => SiteKind.circle) (D.setLegs () (lapSort f (l ++ [a]))) := by
  have ha : a ∉ l := (List.nodup_cons.mp (h.nodup_iff.mpr (D.legs_nodup ()))).1
  let e : (D.L → Fin n) ≃ (D.L → Fin n) :=
    { toFun := fun f => Function.update f a (finRotate n (f a))
      invFun := fun f => Function.update f a ((finRotate n).symm (f a))
      left_inv := fun f => by
        beta_reduce
        rw [Function.update_self, Equiv.symm_apply_apply, Function.update_idem,
          Function.update_eq_self]
      right_inv := fun f => by
        beta_reduce
        rw [Function.update_self, Equiv.apply_symm_apply, Function.update_idem,
          Function.update_eq_self] }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun f _ => ?_
  change of k _ (D.setLegs () (lapSort (Function.update f a (finRotate n (f a))) (a :: l))) = _
  rcases lapSort_cons_update_finRotate f ha with h1 | ⟨m, h1, h2⟩
  · rw [h1]
  · have hm : (a :: m).Perm (D.legs ()) := h1 ▸ (lapSort_perm _ _).trans h
    rw [h1, h2]
    exact (of_iso (Iso.setLegs_rotate (κ := fun _ : Unit => SiteKind.circle) D rfl hm)).symm

/-- Rotating the list of the legs does not change the sum, over all lifts, of the classes of the
diagrams with the legs sorted by sheets. -/
theorem sum_of_setLegs_lapSort_rotate (D : TangleDiagram Unit) (j : ℕ) :
    ∀ {l : List D.L}, l.Perm (D.legs ()) →
      ∑ f : D.L → Fin n,
          of k (fun _ : Unit => SiteKind.circle) (D.setLegs () (lapSort f (l.rotate j))) =
        ∑ f : D.L → Fin n,
          of k (fun _ : Unit => SiteKind.circle) (D.setLegs () (lapSort f l)) := by
  induction j with
  | zero =>
    intro l _
    rw [List.rotate_zero]
  | succ j ih =>
    intro l hl
    cases l with
    | nil => rw [List.rotate_nil]
    | cons a l =>
      rw [List.rotate_cons_succ, ih ((List.perm_append_singleton a l).trans hl)]
      exact (sum_of_setLegs_lapSort_cons k n D hl).symm

/-- Identified diagrams on the circle have the same sum of cables. -/
theorem cableSum_iso (D E : TangleDiagram Unit)
    (h : Iso (fun _ : Unit => SiteKind.circle) D E) :
    ∑ f : E.L → Fin n, of k (fun _ : Unit => SiteKind.circle) (E.cable f) =
      ∑ f : D.L → Fin n, of k (fun _ : Unit => SiteKind.circle) (D.cable f) := by
  obtain ⟨fV, g, hgraph, hlegs⟩ := h
  have hrot : (E.legs ()).IsRotated ((D.legs ()).map g) := hlegs ()
  obtain ⟨j, hj⟩ := hrot.symm
  rw [← List.map_rotate] at hj
  have hperm : ((D.legs ()).rotate j).Perm (D.legs ()) := List.rotate_perm _ _
  have hD : ∑ f : D.L → Fin n, of k (fun _ : Unit => SiteKind.circle) (D.cable f) =
      ∑ f : D.L → Fin n, of k (fun _ : Unit => SiteKind.circle)
        (D.setLegs () (lapSort f ((D.legs ()).rotate j))) :=
    (sum_of_setLegs_lapSort_rotate k n D j (List.Perm.refl _)).symm
  rw [hD, ← Equiv.sum_comp (Equiv.arrowCongr g (Equiv.refl (Fin n)))]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine of_iso ⟨fV, g, hgraph, fun s => ?_⟩
  have hf : (Equiv.arrowCongr g (Equiv.refl (Fin n)) f) ∘ g = f := by
    funext x
    simp
  change List.IsRotated ((E.cable (Equiv.arrowCongr g (Equiv.refl (Fin n)) f)).legs ())
    (((D.setLegs () (lapSort f ((D.legs ()).rotate j))).legs ()).map g)
  rw [cable_legs, setLegs_legs_self D ((lapSort_perm _ _).trans hperm), ← hj, lapSort_map, hf]
  exact List.IsRotated.refl _

/-- The antisymmetry relation for the sum of the cables. -/
theorem cableSum_swapSlots (D : TangleDiagram Unit) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    ∑ f : (D.swapSlots v i j).L → Fin n,
        of k (fun _ : Unit => SiteKind.circle) ((D.swapSlots v i j).cable f) =
      - ∑ f : D.L → Fin n, of k (fun _ : Unit => SiteKind.circle) (D.cable f) := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun f _ => of_swapSlots (D.cable f) v hij

/-- The IHX relation for the sum of the cables. -/
theorem cableSum_ihx (D : TangleDiagram Unit) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    ∑ f : D.L → Fin n, of k (fun _ : Unit => SiteKind.circle) (D.cable f) =
      ∑ f : (D.ihxSwap v w 1 hD (by decide)).L → Fin n,
          of k (fun _ : Unit => SiteKind.circle) ((D.ihxSwap v w 1 hD (by decide)).cable f) +
        ∑ f : (D.ihxSwap v w 2 hD (by decide)).L → Fin n,
          of k (fun _ : Unit => SiteKind.circle) ((D.ihxSwap v w 2 hD (by decide)).cable f) := by
  refine Eq.trans ?_ Finset.sum_add_distrib
  exact Finset.sum_congr rfl fun f _ => of_ihx (D.cable f) hD hvw

end TangleSpace

end Jacobi
