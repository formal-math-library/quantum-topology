import Canon.Bridge.Proofs.Diagram.SlotCode

/-!
# Codes of link diagrams with the over strands on fixed slots

A code `Canon.UnorientedDiagram` has the over strand of every crossing on the slots `1` and `3`, a
code `Diagram.PD` marks the over strands by labels and is planar. Planar codes of the first kind are
read as codes of the second kind by `Diagram.PD.ofUnoriented`, and codes of the second kind as codes
of the first kind by `Diagram.PD.toUnoriented`. These maps are inverse to each other: one way round
exactly, the other way round up to a relabelling.

## Main results

* `Published2.Links.Diagram.toUnoriented_ofUnoriented`: the exact round trip.
* `Published2.Links.Diagram.isIso_iff_iso_ofUnoriented`, `iso_iff_isIso_toUnoriented`: the
  relabellings of the two kinds of code correspond.
* `Published2.Links.Diagram.exists_iso_ofUnoriented`: every code `Diagram.PD` is read off from a
  planar code `Canon.UnorientedDiagram`, up to a relabelling.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

/-- In a code read from an unoriented one the slots are the darts. -/
theorem slotShift_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    (ofUnoriented D h).slotShift = fun _ => 0 :=
  funext fun _ => if_pos rfl

/-- Reading a planar unoriented code as a labelled code and back gives the code itself. -/
theorem toUnoriented_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    (ofUnoriented D h).toUnoriented = D := by
  rw [← slotCode_slotShift, slotShift_ofUnoriented, slotCode_zero_ofUnoriented]

/-- Planar unoriented codes are isomorphic exactly when the labelled codes read from them are
relabellings of each other. -/
theorem isIso_iff_iso_ofUnoriented {D D' : Canon.UnorientedDiagram} (h : D.IsPlanar)
    (h' : D'.IsPlanar) : D.IsIso D' ↔ (ofUnoriented D h).Iso (ofUnoriented D' h') :=
  ⟨fun e => e.iso_ofUnoriented h h', fun e => by
    simpa only [toUnoriented_ofUnoriented] using e.isIso_toUnoriented⟩

/-- Labelled codes are relabellings of each other exactly when the unoriented codes read from them
are isomorphic. -/
theorem iso_iff_isIso_toUnoriented {P Q : PD} : P.Iso Q ↔ P.toUnoriented.IsIso Q.toUnoriented :=
  ⟨Iso.isIso_toUnoriented, fun e => (iso_ofUnoriented_toUnoriented P).symm.trans
    ((e.iso_ofUnoriented P.isPlanar_toUnoriented Q.isPlanar_toUnoriented).trans
      (iso_ofUnoriented_toUnoriented Q))⟩

/-- Every labelled code is, up to a relabelling, read from a planar unoriented code. -/
theorem exists_iso_ofUnoriented (P : PD) :
    ∃ (D : Canon.UnorientedDiagram) (h : D.IsPlanar), (ofUnoriented D h).Iso P :=
  ⟨P.toUnoriented, P.isPlanar_toUnoriented, iso_ofUnoriented_toUnoriented P⟩

end Published2.Links.Diagram
