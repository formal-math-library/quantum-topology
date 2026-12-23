/-
Reflected oriented diagrams and reflected oriented codes.
-/
import Canon.Lemmas.Links3.Proofs.Diagram.ReflectedDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Reflected
import Canon.Published3.Diagram.OrientedReflection

/-!
# Reflected oriented diagrams

`Canon.LinkDiagram.reflect` exchanges the slots `1` and `3` at every crossing of an oriented code
and changes every sign. On the abstract link diagram of the code this is the official reflection
`Published3.OrientedAbstractLinkDiagram.reflect`, under which the curves keep their directions.
-/

namespace Published3.Links

open AbstractDiagram

/-- **Reflected oriented diagrams.** The reflected oriented code is the code of the reflected
diagram. -/
theorem oriented_reflect_agreement (D : Canon.LinkDiagram) :
    ofOrientedCode D.reflect = (ofOrientedCode D).reflect := by
  have ho : (ofOrientedCode D.reflect).out = (ofOrientedCode D).reflect.out := by
    have key : ∀ (p : Bool) (i : Fin 4), (![false, !p, true, !!p] : Fin 4 → Bool) i =
        (![false, p, true, !p] : Fin 4 → Bool) (-i) := by decide
    exact funext fun x => key (D.isPositive x.1) x.2
  have key : ∀ P Q : OrientedAbstractLinkDiagram,
      P.toAbstractLinkDiagram = Q.toAbstractLinkDiagram → HEq P.out Q.out → P = Q := by
    rintro ⟨P, o, _, _⟩ ⟨Q, o', _, _⟩ (rfl : P = Q) h
    obtain rfl : o = o' := eq_of_heq h
    rfl
  exact key _ _ (reflect_agreement D.toUnorientedDiagram) (heq_of_eq ho)

end Published3.Links
