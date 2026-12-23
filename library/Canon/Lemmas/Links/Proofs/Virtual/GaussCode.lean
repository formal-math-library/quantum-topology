import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Virtual.Arrow.CodeComponents
import Canon.Topology.Knot.Virtual.Link
import Mathlib.Logic.Equiv.Bool

/-!
# Signed Gauss codes and Gauss diagrams on several circles

A signed Gauss code `Reidemeister.GaussCode` and a Gauss diagram `LinkGaussDiagram` are the same
data: the crossings are the arrows, which point from the upper to the lower strand, and the
successor permutation steps along the components, which are the circles. We prove that they have the
same number of components.

## Main definitions

* `Published.Links.GaussCode.diagramEquiv`: signed Gauss codes with numbered crossings are Gauss
  diagrams.

## Main results

* `Published.Links.GaussCode.componentCount_eq`: the number of components of a signed Gauss code is
  the number of circles of its Gauss diagram.
-/

open Equiv Reidemeister

namespace Published.Links.GaussCode

/-- The upper strand at a crossing is the tail of its arrow and the lower strand is the head: the
first is marked by `true` in a signed Gauss code and by `false` in a Gauss diagram. -/
def endEquiv (m : ℕ) : Fin m × Bool ≃ Fin m × Bool :=
  (Equiv.refl (Fin m)).prodCongr boolNot

/-- Signed Gauss codes with numbered crossings are Gauss diagrams on several circles: the crossings
are the arrows, with the same signs, and the components without crossings are the circles without
arrow ends. -/
def diagramEquiv : (Σ m, Reidemeister.GaussCode (Fin m)) ≃ LinkGaussDiagram where
  toFun G :=
    ⟨G.1, (endEquiv G.1).permCongr G.2.nxt, fun c => if G.2.sgn c then 1 else -1, G.2.loops⟩
  invFun A := ⟨A.m, (endEquiv A.m).symm.permCongr A.next, fun c => decide (A.sign c = 1), A.free⟩
  left_inv := fun ⟨m, G⟩ => congrArg (Sigma.mk m) <| Reidemeister.GaussCode.ext
    ((endEquiv m).permCongr.symm_apply_apply G.nxt)
    (funext fun c => by cases h : G.sgn c <;> simp [h]) rfl
  right_inv := by
    rintro ⟨m, f, s, l⟩
    simp only [LinkGaussDiagram.mk.injEq, heq_eq_eq, true_and, and_true]
    refine ⟨(endEquiv m).permCongr.apply_symm_apply f, funext fun c => ?_⟩
    rcases Int.units_eq_one_or (s c) with h | h <;> simp [h]

/-- **The number of components.** However the crossings of a signed Gauss code `G` are numbered, the
number `Virtual.Arrow.componentCount` of its components is the number
`LinkGaussDiagram.numCircles` of the circles of its Gauss diagram. -/
theorem componentCount_eq {C : Type*} [Fintype C] [DecidableEq C] (G : Reidemeister.GaussCode C)
    {m : ℕ} (e : C ≃ Fin m) :
    Virtual.Arrow.componentCount G = (diagramEquiv ⟨m, G.map e⟩).numCircles := by
  rw [Virtual.Arrow.componentCount, LinkGaussDiagram.numCircles,
    ← Diagram.numCycles_eq_natCard_sameCycle]
  congr 1
  refine Diagram.numCycles_eq_of_conj (e.prodCongr boolNot) _ _ fun x => ?_
  have h : (e.prodCongr (Equiv.refl Bool)).symm ((endEquiv m).symm (e.prodCongr boolNot x)) =
      x := by
    simp [endEquiv, Prod.map]
  exact congrArg (fun y => endEquiv m (e.prodCongr (Equiv.refl Bool) (G.nxt y))) h

end Published.Links.GaussCode
