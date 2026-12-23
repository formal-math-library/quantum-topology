import Canon.Lemmas.Links2.Proofs.LegLabels.Relabel
import Canon.Other.Proofs.Lemmas.FiniteType.Strut.Powers

/-!
# The disjoint union of labelled struts

The proofs number the legs of `k` struts between the colours `x` and `y`, those of colour `x` first.
Officially the legs of the strut `i` are `(i, 0)`, of colour `x`, and `(i, 1)`, of colour `y`.

## Main statement

* `Published2.Links.LegLabels.toMixed_struts`: the two diagrams are the same.
-/

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram
open Published2.Links.Jacobi (Tip)

namespace Published2.Links.LegLabels

variable {C : Type} (x y : C) (k : ℕ)

/-- The legs of the official struts are the legs of the struts of the proofs. -/
def strutTips : Fin k × Fin 2 ≃ Tip (struts x y k) :=
  (Equiv.mk (fun l => if l.2 = 0 then .inl l.1 else .inr l.1) (Sum.elim (·, 0) (·, 1))
    (fun ⟨i, e⟩ => by fin_cases e <;> rfl) (fun l => by rcases l with i | i <;> rfl) :
      Fin k × Fin 2 ≃ Fin k ⊕ Fin k).trans <|
    finSumFinEquiv.trans (Equiv.emptySum (Σ x : (Skeleton.strands 0).Component, Fin 0) _).symm

/-- The **struts** of the proofs are the official ones: a bijection of the legs keeps the edges and
the colours. -/
theorem toMixed_struts :
    let D := toMixed (struts x y k) (hasNoClosedComponent_struts x y k)
    D.toDiagram = (Published2.LegLabels.struts k x y).toDiagram.map
      (TangleDiagram.halfEdgeEquiv (Equiv.equivOfIsEmpty Empty (Fin 0)) (strutTips x y k)) ∧
    ∀ l, D.place (strutTips x y k l) =
      ((Published2.LegLabels.struts k x y).place l).map (Sum.map Empty.elim Empty.elim) id := by
  refine ⟨Diagram.ext fun a => ?_, fun
    | (i, 0) => congrArg Sum.inr (colour_struts_castAdd (x := x) (y := y) i)
    | (i, 1) => congrArg Sum.inr (colour_struts_natAdd (x := x) (y := y) i)⟩
  obtain ⟨a, rfl⟩ := (strutsEnd_bijective k).2 a
  have h := Diagram.map_pair_apply (TangleDiagram.halfEdgeEquiv
    (Equiv.equivOfIsEmpty Empty (Fin 0)) (strutTips x y k))
    (Published2.LegLabels.struts k x y).toDiagram
  rcases a with i | i
  exacts [(mate_struts _).trans (h (.inr (i, 0))).symm,
    (mate_struts _).trans (h (.inr (i, 1))).symm]

end Published2.Links.LegLabels
