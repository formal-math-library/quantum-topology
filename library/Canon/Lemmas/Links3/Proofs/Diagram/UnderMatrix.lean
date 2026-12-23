import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.UnderPairing

/-!
# Linking numbers counted at the passages under a component

An oriented diagram `(P, o)` and its code `P.toLinkDiagram o` have the same components, and every
planar code is the code of an oriented diagram. Under this identification the matrix of the signed
numbers of passages under a component has the official linking numbers as its entries.

## Main results

* `Published3.Links.underMatrix_toLinkDiagram`: the entries are the linking numbers.
* `Published3.Links.exists_toLinkDiagram_eq`: every planar code is the code of an oriented diagram.
-/

namespace Published3.Links

open Diagram

/-- The signed number of the passages of one component under another is the linking number of the
second with the first. -/
theorem underMatrix_toLinkDiagram (P : PD) (o : P.Orientation) (a b : P.Component) :
    (P.toLinkDiagram o).underMatrix (P.componentEquiv o a) (P.componentEquiv o b) =
      P.linking o b a := by
  simp only [PD.linking, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(P.componentAt_toLinkDiagram o c).1, (P.componentAt_toLinkDiagram o c).2]
  simp only [Equiv.apply_eq_iff_eq, and_comm]
  rfl

/-- The matrix of the passages under a component is the official linking matrix, once the components
are identified. -/
theorem underMatrix_submatrix_componentEquiv (P : PD) (o : P.Orientation) :
    (P.toLinkDiagram o).underMatrix.submatrix (P.componentEquiv o) (P.componentEquiv o) =
      P.linkingMatrix o := by
  ext a b
  exact underMatrix_toLinkDiagram P o a b

/-- Every planar code is the code of an oriented diagram. -/
theorem exists_toLinkDiagram_eq {D : Canon.LinkDiagram} (h : D.IsPlanar) :
    ∃ (P : PD) (o : P.Orientation), P.toLinkDiagram o = D := by
  have hmk : ∀ {n m : ℕ} {e e' : Equiv.Perm (Fin n × Fin 4)} {p p' : Fin n → Bool} (h₁ h₁' h₂ h₂')
      (h₃ h₃'), e = e' → p = p' → (⟨⟨n, m, e, h₁, h₂⟩, p, h₃⟩ : Canon.LinkDiagram) =
        ⟨⟨n, m, e', h₁', h₂'⟩, p', h₃'⟩ := by
    rintro n m e _ p _ _ _ _ _ _ _ rfl rfl
    rfl
  set P := PD.ofUnoriented D.toUnorientedDiagram h
  set o := PD.ofLinkOrientation D h
  refine ⟨P, o, hmk _ _ _ _ _ _ (Equiv.ext fun x => ?_) (funext fun c => ?_)⟩
  · have hx : ∀ y : Fin D.numCrossings × Fin 4, P.slotDart o y = y := fun y =>
      Prod.ext rfl (zero_add ((ZMod.finEquiv 4) y.2))
    exact ((hx _).symm.trans (PD.slotDart_toLinkDiagram_edge P o x)).trans (congrArg D.edge (hx x))
  · show ((false == D.isPositive c) != true) = D.isPositive c
    cases D.isPositive c <;> rfl

end Published3.Links
