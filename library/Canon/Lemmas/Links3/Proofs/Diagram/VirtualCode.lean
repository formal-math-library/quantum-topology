import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.Diagram.MoveErase
import Canon.Lemmas.Diagram.MoveSigns
import Canon.StandardForms.VirtualAlexander

/-!
# The code of a virtual link diagram

An oriented virtual link diagram `Virtual.OrientedDiagram` is drawn in the plane with its virtual
crossings.  Forgetting these leaves the code `Canon.LinkDiagram` of its classical crossings, in
which an edge runs straight through the virtual crossings on its way.

## Main definitions

* `Published3.Links.VirtualCode.virtualCode`: the code of an oriented virtual link diagram.

## Main results

* `Published3.Links.VirtualCode.numPositive_virtualCode`: it has the same number of positive
  crossings.
* `Published3.Links.VirtualCode.numPositive_eq`: every planar code is that of a diagram without
  virtual crossings, with the same number of positive crossings.
-/

open Diagram

namespace Published3.Links.VirtualCode

variable (X : Virtual.OrientedDiagram)

/-- The crossings of the list of virtual crossings are the virtual ones. -/
theorem notMem_virtualCrossings {c : X.code.Crossing} :
    c ∉ X.virtualCrossings ↔ X.isVirtual c = false := by
  simp [Virtual.OrientedDiagram.virtualCrossings]

/-- The ends of strands at the numbered classical crossings, counted anticlockwise from the end at
which the lower strand arrives. -/
def classicalSlot {n : ℕ} (ν : Fin n ≃ X.ClassicalCrossing) :
    Fin n × Fin 4 ≃ {d : X.code.Dart // d.1 ∉ X.virtualCrossings} where
  toFun x := ⟨X.code.slotDart X.orientation ((ν x.1).1, x.2),
    (notMem_virtualCrossings X).2 (ν x.1).2⟩
  invFun d := (ν.symm ⟨d.1.1, (notMem_virtualCrossings X).1 d.2⟩,
    ((X.code.slotDart X.orientation).symm d.1).2)
  left_inv x := Prod.ext (ν.symm_apply_apply x.1) (congrArg Prod.snd
    ((X.code.slotDart X.orientation).symm_apply_apply ((ν x.1).1, x.2)) :)
  right_inv d := by
    refine Subtype.ext ?_
    show X.code.slotDart X.orientation ((ν (ν.symm _)).1, _) = d.1
    rw [ν.apply_symm_apply]
    exact (X.code.slotDart X.orientation).apply_symm_apply d.1

/-- The arcs between the classical crossings, going straight on at the virtual ones, as a pairing
of the ends of strands at the classical crossings. -/
def classicalArc : Equiv.Perm {d : X.code.Dart // d.1 ∉ X.virtualCrossings} :=
  Function.Involutive.toPerm
    (fun d => ⟨X.code.straightened X.virtualCrossings d.1, X.code.straightened_fst_not_mem d.2⟩)
    fun d => Subtype.ext (X.code.straightened_straightened X.virtualCrossings d.1)

/-- The code of an oriented virtual link diagram with numbered classical crossings: its classical
crossings, joined by the strands between them, which go straight on at the virtual crossings. -/
def virtualCode {n : ℕ} (ν : Fin n ≃ X.ClassicalCrossing) : Canon.LinkDiagram where
  numCrossings := n
  numFreeCircles := X.numCrossingFreeComponents
  edge := (classicalSlot X ν).trans ((classicalArc X).trans (classicalSlot X ν).symm)
  edge_edge x := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (congrArg (classicalSlot X ν).symm (Subtype.ext
      (X.code.straightened_straightened X.virtualCrossings _))).trans
        ((classicalSlot X ν).symm_apply_apply x)
  edge_ne x h := X.code.straightened_ne X.virtualCrossings (classicalSlot X ν x).1
    (congrArg Subtype.val ((classicalSlot X ν).symm_apply_eq.1 h) :)
  isPositive i := X.code.isPositiveAt X.orientation (ν i).1
  edge_outgoing x := by
    have hout : ∀ y : Fin n × Fin 4, (![false, X.code.isPositiveAt X.orientation (ν y.1).1, true,
        !X.code.isPositiveAt X.orientation (ν y.1).1] : Fin 4 → Bool) y.2 =
          X.orientation.out (classicalSlot X ν y).1 := fun y =>
      (X.code.out_slotDart X.orientation ((ν y.1).1, y.2)).symm
    refine (hout _).trans (Eq.trans ?_ (congrArg (!·) (hout x).symm))
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact X.orientation.out_straightened X.virtualCrossings _

/-- The arcs between the classical crossings are the edges of the code. -/
theorem classicalSlot_edge_virtualCode {n : ℕ} (ν : Fin n ≃ X.ClassicalCrossing)
    (x : Fin n × Fin 4) : ((classicalSlot X ν ((virtualCode X ν).edge x)).1 : X.code.Dart) =
      X.code.straightened X.virtualCrossings (classicalSlot X ν x).1 :=
  congrArg Subtype.val ((classicalSlot X ν).apply_symm_apply _)

/-- An oriented virtual link diagram has as many positive crossings as its code. -/
theorem numPositive_virtualCode {n : ℕ} (ν : Fin n ≃ X.ClassicalCrossing) :
    (virtualCode X ν).numPositive = StandardForms.VirtualAlexander.numPositive X := by
  refine Finset.card_equiv ν fun i => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [PD.sign_eq_ite_isPositiveAt]
  show X.code.isPositiveAt X.orientation (ν i).1 = true ↔ _
  cases X.code.isPositiveAt X.orientation (ν i).1 <;> simp

/-- A planar oriented code, drawn without virtual crossings. -/
def planarDiagram (D : Canon.LinkDiagram) (h : D.IsPlanar) : Virtual.OrientedDiagram where
  code := PD.ofUnoriented D.toUnorientedDiagram h
  isVirtual _ := false
  oddOver_of_isVirtual _ hc := Bool.noConfusion hc
  orientation := PD.ofLinkOrientation D h

/-- A planar oriented code has as many positive crossings as the diagram without virtual crossings
that it describes. -/
theorem numPositive_eq (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    D.numPositive = StandardForms.VirtualAlexander.numPositive (planarDiagram D h) := by
  refine Finset.card_equiv (Equiv.subtypeUnivEquiv fun _ => rfl).symm fun c => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (PD.sign_ofLinkOrientation_eq_one_iff D h c).symm

end Published3.Links.VirtualCode
