import Canon.Lemmas.Diagram.Raw.Examples
import Canon.Lemmas.GaussDiagram.RawCode
import Canon.Published2.VirtualLink.GaussDiagram

/-!
# The raw code of the virtual Hopf link

The proofs record the virtual Hopf link as a raw code, `Diagram.RawPD.virtualHopf`: one crossing,
each of whose two strands closes up.  The official datum is its Gauss diagram
`Published2.VirtualLink.virtualHopfDiagram s` with one arrow of sign `s`, which has a raw code as
every Gauss diagram does.  For the negative link this is the same code, and for the positive link
it is the same code with the ends at the crossing counted from the next one.

## Main results

* `rawCode_virtualHopfDiagram`, `rawCode_virtualHopfDiagram_one`: the raw codes of the Gauss
  diagrams of both virtual Hopf links.
-/

open Diagram

namespace Published2.Links.HopfCode

/-- Raw codes with one crossing and the same arcs, strands and free components are equal. -/
theorem eq_of_one {D D' : RawPD} (h : D.numCrossings = 1) (h' : D'.numCrossings = 1)
    (he : ∀ i : ZMod 4, (D.edge (⟨0, by omega⟩, i)).2 = (D'.edge (⟨0, by omega⟩, i)).2)
    (ho : ∀ i : ZMod 4, D.isOver (⟨0, by omega⟩, i) = D'.isOver (⟨0, by omega⟩, i))
    (hl : D.loops = D'.loops) : D = D' := by
  obtain ⟨n, e, h₁, h₂, o, h₃, l⟩ := D
  obtain ⟨n', e', h₁', h₂', o', h₃', l'⟩ := D'
  simp only at h h'
  subst h h'
  obtain rfl : l = l' := hl
  obtain rfl : e = e' := funext fun ⟨c, i⟩ => by
    obtain rfl := Subsingleton.elim c 0
    exact Prod.ext (Subsingleton.elim _ _) (he i)
  obtain rfl : o = o' := funext fun ⟨c, i⟩ => by
    obtain rfl := Subsingleton.elim c 0
    exact ho i
  rfl

/-- **The raw code of the virtual Hopf link is that of its Gauss diagram**: for the negative link
the two codes are equal. -/
theorem rawCode_virtualHopfDiagram :
    (VirtualLink.virtualHopfDiagram (-1)).rawCode = RawPD.virtualHopf :=
  eq_of_one rfl rfl (by decide) (by decide) (by decide)

/-- For the positive virtual Hopf link the two codes agree if the end `i` at the crossing of the
Gauss diagram is taken to the end `i + 1`. -/
theorem rawCode_virtualHopfDiagram_one :
    (VirtualLink.virtualHopfDiagram 1).rawCode.loops = RawPD.virtualHopf.loops ∧
      ∀ i : ZMod 4, ((VirtualLink.virtualHopfDiagram 1).rawCode.edge ((0 : Fin 1), i)).2 + 1 =
          (RawPD.virtualHopf.edge ((0 : Fin 1), i + 1)).2 ∧
        (VirtualLink.virtualHopfDiagram 1).rawCode.isOver ((0 : Fin 1), i) =
          RawPD.virtualHopf.isOver ((0 : Fin 1), i + 1) := by
  decide

end Published2.Links.HopfCode
